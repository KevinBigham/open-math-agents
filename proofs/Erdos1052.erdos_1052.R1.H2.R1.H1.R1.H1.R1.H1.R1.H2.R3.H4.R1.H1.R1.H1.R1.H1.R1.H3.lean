/-
Copyright (c) 2026 KevinBigham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KevinBigham
Assisted by GPT-6 Astra Pro.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

/-!
A finite exact certificate for the 17 → 31 → 61 → 67 branch of Erdős 1052.

This completes H3 of the merged reduction in PR #94278 by TheBarLab,
submitted with Gemini 4 Neon attribution:
https://github.com/lefttosolve2/open-math-agents/pull/94278
The imported chain includes eilamc14's PR #70426 and KevinBigham/Codex's
PR #58318. Their existing reductions supply the endpoint-family theorem.
This file supplies one complete 255-state family for its exact remaining H3.
It does not claim to solve the full Erdős 1052 problem.
The search program only proposes the data below. Lean checks all arithmetic,
all proper-divisor receipts, all finite universal domains, and all successors.
No primality oracle or untrusted evaluation is used by this proof.
The finite checks are ordered by support subset. The proved value_one_le
bound skips a whole power range when its smallest candidate is already too large.
Each row checks successors against its own small index set; every found index
is checked to be in range and is then embedded into the same global Family.
-/
open Finset

namespace Endpoint94278H3

private inductive DivTree where
  | nil
  | node (key factor : ℕ) (left right : DivTree)

private def DivTree.lookup : DivTree → ℕ → ℕ
  | .nil, _ => 0
  | .node k d left right, n =>
    if n < k then left.lookup n else if n = k then d else right.lookup n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def divisors : DivTree :=
  (.node 4966513935 3 (.node 16777167 3 (.node 131055 3 (.node 5631 3 (.node 973 7 (.node 285 3 (.node 207 3 (.node 133 7 (.node 121 11 (.node 87 3 .nil .nil) (.node 129 3 .nil .nil)) (.node 175 5 (.node 159 3 .nil .nil) (.node 205 5 .nil .nil))) (.node 253 11 (.node 219 3 (.node 217 7 .nil .nil) (.node 243 3 .nil .nil)) (.node 259 7 (.node 255 3 .nil .nil) (.node 267 3 .nil .nil)))) (.node 511 7 (.node 411 3 (.node 319 11 (.node 315 3 .nil .nil) (.node 351 3 .nil .nil)) (.node 435 3 (.node 415 5 .nil .nil) (.node 507 3 .nil .nil))) (.node 639 3 (.node 625 5 (.node 535 5 .nil .nil) (.node 627 3 .nil .nil)) (.node 831 3 (.node 703 19 .nil .nil) (.node 871 13 .nil .nil))))) (.node 2511 3 (.node 1407 3 (.node 1071 3 (.node 1015 5 (.node 975 3 .nil .nil) (.node 1023 3 .nil .nil)) (.node 1255 5 (.node 1251 3 .nil .nil) (.node 1341 3 .nil .nil))) (.node 1947 3 (.node 1645 5 (.node 1473 3 .nil .nil) (.node 1647 3 .nil .nil)) (.node 2047 23 (.node 2031 3 .nil .nil) (.node 2265 3 .nil .nil)))) (.node 4063 17 (.node 3291 3 (.node 2815 5 (.node 2793 3 .nil .nil) (.node 2947 7 .nil .nil)) (.node 3453 3 (.node 3295 5 .nil .nil) (.node 3895 5 .nil .nil))) (.node 4531 23 (.node 4285 5 (.node 4095 3 .nil .nil) (.node 4287 3 .nil .nil)) (.node 5007 3 (.node 5005 5 .nil .nil) (.node 5587 37 .nil .nil)))))) (.node 32511 3 (.node 13167 3 (.node 8575 5 (.node 6885 3 (.node 6583 29 (.node 5895 3 .nil .nil) (.node 6591 3 .nil .nil)) (.node 8127 3 (.node 7791 3 .nil .nil) (.node 8571 3 .nil .nil))) (.node 10713 3 (.node 10011 3 (.node 9063 3 .nil .nil) (.node 10015 5 .nil .nil)) (.node 11263 7 (.node 11175 3 .nil .nil) (.node 11791 13 .nil .nil)))) (.node 20031 3 (.node 17017 7 (.node 16255 5 (.node 13771 47 .nil .nil) (.node 16383 3 .nil .nil)) (.node 17151 3 (.node 17143 7 .nil .nil) (.node 18105 3 .nil .nil))) (.node 23583 3 (.node 22351 7 (.node 21427 7 .nil .nil) (.node 22527 3 .nil .nil)) (.node 31165 5 (.node 26335 5 .nil .nil) (.node 31167 3 .nil .nil))))) (.node 65023 7 (.node 42855 3 (.node 34287 3 (.node 32763 3 (.node 32761 181 .nil .nil) (.node 32767 7 .nil .nil)) (.node 40045 5 (.node 36211 7 .nil .nil) (.node 40047 3 .nil .nil))) (.node 52671 3 (.node 45055 5 (.node 44703 3 .nil .nil) (.node 47145 3 .nil .nil)) (.node 62331 3 (.node 55065 3 .nil .nil) (.node 62335 5 .nil .nil)))) (.node 89407 29 (.node 68575 5 (.node 65527 7 (.node 65523 3 .nil .nil) (.node 65535 3 .nil .nil)) (.node 80091 3 (.node 72423 3 .nil .nil) (.node 80095 5 .nil .nil))) (.node 124663 7 (.node 105343 7 (.node 90111 3 .nil .nil) (.node 123697 7 .nil .nil)) (.node 130047 3 (.node 124671 3 .nil .nil) (.node 131047 7 .nil .nil))))))) (.node 1672335 3 (.node 498687 3 (.node 274303 19 (.node 210687 3 (.node 180223 229 (.node 160191 3 (.node 137151 3 .nil .nil) (.node 178815 3 .nil .nil)) (.node 188583 3 (.node 188581 17 .nil .nil) (.node 209041 7 .nil .nil))) (.node 260095 5 (.node 249327 3 (.node 247395 3 .nil .nil) (.node 249343 23 .nil .nil)) (.node 262141 11 (.node 262095 3 .nil .nil) (.node 262143 3 .nil .nil)))) (.node 360381 3 (.node 320367 3 (.node 289695 3 (.node 289693 19 .nil .nil) (.node 320365 5 .nil .nil)) (.node 342825 3 (.node 320383 7 .nil .nil) (.node 357631 43 .nil .nil))) (.node 418083 3 (.node 377163 3 (.node 360447 3 .nil .nil) (.node 377167 7 .nil .nil)) (.node 440505 3 (.node 421375 5 .nil .nil) (.node 498655 5 .nil .nil))))) (.node 836167 71 (.node 640731 3 (.node 544321 113 (.node 524191 19 (.node 520191 3 .nil .nil) (.node 524283 3 .nil .nil)) (.node 579387 3 (.node 548607 3 .nil .nil) (.node 579391 29 .nil .nil))) (.node 715263 3 (.node 640767 3 (.node 640735 5 .nil .nil) (.node 685651 773 .nil .nil)) (.node 754327 7 (.node 720895 5 .nil .nil) (.node 754335 3 .nil .nil)))) (.node 1097215 5 (.node 1048383 3 (.node 997311 3 (.node 842751 3 .nil .nil) (.node 1040383 17 .nil .nil)) (.node 1048575 3 (.node 1048567 13 .nil .nil) (.node 1088643 3 .nil .nil))) (.node 1441525 5 (.node 1281471 3 (.node 1158775 5 .nil .nil) (.node 1430527 7 .nil .nil)) (.node 1441791 3 (.node 1441527 3 .nil .nil) (.node 1508655 3 .nil .nil)))))) (.node 6034623 3 (.node 3371007 3 (.node 2194431 3 (.node 2097145 5 (.node 2096767 233 (.node 2080767 3 .nil .nil) (.node 2097135 3 .nil .nil)) (.node 2097151 7 (.node 2097147 3 .nil .nil) (.node 2177287 7 .nil .nil))) (.node 2883051 3 (.node 2562925 5 (.node 2317551 3 .nil .nil) (.node 2562927 3 .nil .nil)) (.node 3344671 11 (.node 3017311 11 .nil .nil) (.node 3371005 5 .nil .nil)))) (.node 4194295 5 (.node 4160773 113 (.node 3989245 5 (.node 3958081 1249 .nil .nil) (.node 3989247 3 .nil .nil)) (.node 4193535 3 (.node 4161535 5 .nil .nil) (.node 4194291 3 .nil .nil))) (.node 4635103 11 (.node 4354575 3 (.node 4194303 3 .nil .nil) (.node 4388863 223 .nil .nil)) (.node 5125855 5 (.node 5125851 3 .nil .nil) (.node 5766103 7 .nil .nil))))) (.node 8777727 3 (.node 8323071 3 (.node 7916163 3 (.node 6742011 3 (.node 6689343 3 .nil .nil) (.node 6742015 5 .nil .nil)) (.node 7978495 5 (.node 7978491 3 .nil .nil) (.node 8321547 3 .nil .nil))) (.node 8388583 7 (.node 8388541 7 (.node 8387071 7 .nil .nil) (.node 8388543 3 .nil .nil)) (.node 8388607 47 (.node 8388591 3 .nil .nil) (.node 8709151 11 .nil .nil)))) (.node 15832327 7 (.node 11532207 3 (.node 10251703 7 (.node 9270207 3 .nil .nil) (.node 10251711 3 .nil .nil)) (.node 13484023 7 (.node 12069247 1109 .nil .nil) (.node 13484031 3 .nil .nil))) (.node 16646143 113 (.node 15956991 3 (.node 15956983 7 .nil .nil) (.node 16643095 5 .nil .nil)) (.node 16777083 3 (.node 16774143 3 .nil .nil) (.node 16777087 71 .nil .nil)))))))) (.node 536870911 233 (.node 134216671 229 (.node 63827967 3 (.node 33554175 3 (.node 23949913 13 (.node 18540415 5 (.node 17418303 3 (.node 16777215 3 .nil .nil) (.node 17555455 5 .nil .nil)) (.node 20503423 79 (.node 20503407 3 .nil .nil) (.node 23064415 5 .nil .nil))) (.node 31913967 3 (.node 26968047 3 (.node 24138495 3 .nil .nil) (.node 31664655 3 .nil .nil)) (.node 33286191 3 (.node 31913983 139 .nil .nil) (.node 33292287 3 .nil .nil)))) (.node 37080831 3 (.node 33554431 31 (.node 33554365 5 (.node 33554335 5 .nil .nil) (.node 33554367 3 .nil .nil)) (.node 35110911 3 (.node 34836607 13 .nil .nil) (.node 36791137 2383 .nil .nil))) (.node 48276991 7 (.node 41006815 5 (.node 40686481 11 .nil .nil) (.node 41006847 3 .nil .nil)) (.node 63329311 31 (.node 53936095 5 .nil .nil) (.node 63827935 5 .nil .nil))))) (.node 73582275 3 (.node 67108335 3 (.node 66788737 37 (.node 66584067 3 (.node 66584065 5 .nil .nil) (.node 66584575 5 .nil .nil)) (.node 67096575 3 (.node 67096573 397 .nil .nil) (.node 67108333 17 .nil .nil))) (.node 67108863 3 (.node 67108731 3 (.node 67108671 3 .nil .nil) (.node 67108735 5 .nil .nil)) (.node 70208965 5 (.node 69673215 3 .nil .nil) (.node 70221823 7 .nil .nil)))) (.node 133144767 3 (.node 126658623 3 (.node 82013631 3 (.node 81372963 3 .nil .nil) (.node 82013695 5 .nil .nil)) (.node 127655935 5 (.node 127655871 3 .nil .nil) (.node 133144765 5 .nil .nil))) (.node 133577475 3 (.node 133168135 5 (.node 133168131 3 .nil .nil) (.node 133169151 3 .nil .nil)) (.node 134193151 1381 (.node 134193147 3 .nil .nil) (.node 134216667 3 .nil .nil)))))) (.node 278692863 3 (.node 266289531 3 (.node 140417931 3 (.node 134217463 19 (.node 134216703 3 (.node 134216701 31 .nil .nil) (.node 134217343 13 .nil .nil)) (.node 134217727 7 (.node 134217471 3 .nil .nil) (.node 139346431 7 .nil .nil))) (.node 162745927 43 (.node 148323325 5 (.node 140443647 3 .nil .nil) (.node 148323327 3 .nil .nil)) (.node 253317247 137 (.node 164027391 3 .nil .nil) (.node 255311871 3 .nil .nil)))) (.node 268386303 3 (.node 266337541 131 (.node 266336263 17 (.node 266289535 5 .nil .nil) (.node 266336271 3 .nil .nil)) (.node 267154951 7 (.node 266338303 7 .nil .nil) (.node 268386295 5 .nil .nil))) (.node 268433407 11 (.node 268433343 3 (.node 268433335 5 .nil .nil) (.node 268433403 3 .nil .nil)) (.node 268434927 3 (.node 268434687 3 .nil .nil) (.node 268435455 3 .nil .nil))))) (.node 510623487 3 (.node 325491855 3 (.node 294329103 3 (.node 280887295 5 (.node 280835863 7 .nil .nil) (.node 294329101 11 .nil .nil)) (.node 296646655 5 (.node 296646651 3 .nil .nil) (.node 325491601 89 .nil .nil))) (.node 506634241 83 (.node 328054527 3 (.node 328054525 5 .nil .nil) (.node 328054783 7 .nil .nil)) (.node 510530245 5 (.node 506634495 3 .nil .nil) (.node 510623485 5 .nil .nil)))) (.node 534309903 3 (.node 532672527 3 (.node 532579063 19 (.node 510623743 7 .nil .nil) (.node 532579071 3 .nil .nil)) (.node 532675083 3 (.node 532672543 13 .nil .nil) (.node 532676607 3 .nil .nil))) (.node 536866687 7 (.node 536772607 7 (.node 536772591 3 .nil .nil) (.node 536866671 3 .nil .nil)) (.node 536869375 5 (.node 536866815 3 .nil .nil) (.node 536869855 5 .nil .nil))))))) (.node 2147466685 5 (.node 1073733631 8941 (.node 1021060491 3 (.node 650983203 3 (.node 588658203 3 (.node 561770305 5 (.node 561671727 3 .nil .nil) (.node 561774591 3 .nil .nil)) (.node 593293311 3 (.node 593293303 23 .nil .nil) (.node 620814241 2161 .nil .nil))) (.node 656109567 3 (.node 656109051 3 (.node 650983711 7 .nil .nil) (.node 656109055 5 .nil .nil)) (.node 1013268483 3 (.node 686544337 17 .nil .nil) (.node 1013268991 7 .nil .nil)))) (.node 1065350167 7 (.node 1065158127 3 (.node 1021246975 5 (.node 1021246971 3 .nil .nil) (.node 1021247487 3 .nil .nil)) (.node 1065345055 5 (.node 1065158143 7 .nil .nil) (.node 1065345087 3 .nil .nil))) (.node 1073545215 3 (.node 1068619807 79 (.node 1065353215 5 .nil .nil) (.node 1073545183 1483 .nil .nil)) (.node 1073733613 29 (.node 1073733375 3 .nil .nil) (.node 1073733615 3 .nil .nil))))) (.node 1373088675 3 (.node 1177316415 3 (.node 1123343455 5 (.node 1073741823 3 (.node 1073738751 3 .nil .nil) (.node 1114771455 3 .nil .nil)) (.node 1177316407 24611 (.node 1123540611 3 .nil .nil) (.node 1177316413 7 .nil .nil))) (.node 1301967423 3 (.node 1241628483 3 (.node 1186586607 3 .nil .nil) (.node 1301966407 7 .nil .nil)) (.node 1312218111 3 (.node 1312218103 7 .nil .nil) (.node 1312219135 5 .nil .nil)))) (.node 2130316287 3 (.node 2042493943 7 (.node 2026537983 3 (.node 2026536967 7 .nil .nil) (.node 2042120983 7 .nil .nil)) (.node 2042494975 5 (.node 2042493951 3 .nil .nil) (.node 2130316255 5 .nil .nil))) (.node 2130706431 3 (.node 2130690175 5 (.node 2130690111 3 .nil .nil) (.node 2130700335 3 .nil .nil)) (.node 2147090367 3 (.node 2137239615 3 .nil .nil) (.node 2147090431 7247 .nil .nil)))))) (.node 4261380223 23 (.node 2373173245 5 (.node 2229542911 17 (.node 2147467231 7 (.node 2147466751 31 (.node 2147466687 3 .nil .nil) (.node 2147467227 3 .nil .nil)) (.node 2229542905 5 (.node 2147467263 3 .nil .nil) (.node 2229542907 3 .nil .nil))) (.node 2247098367 3 (.node 2247081223 2851 (.node 2246686911 3 .nil .nil) (.node 2247098365 5 .nil .nil)) (.node 2354632827 3 (.node 2354632815 3 .nil .nil) (.node 2373173215 5 .nil .nil)))) (.node 2746177351 53 (.node 2603934847 83 (.node 2483256967 967 (.node 2373173247 3 .nil .nil) (.node 2603932815 3 .nil .nil)) (.node 2624436223 31 (.node 2624436207 3 .nil .nil) (.node 2624438271 3 .nil .nil))) (.node 4084987887 3 (.node 4084241967 3 (.node 4053075967 71 .nil .nil) (.node 4084958785 5 .nil .nil)) (.node 4260632511 3 (.node 4084989951 3 .nil .nil) (.node 4260632575 5 .nil .nil))))) (.node 4459085811 3 (.node 4294933503 3 (.node 4294180735 5 (.node 4261400671 11 (.node 4261380351 3 .nil .nil) (.node 4274479231 11 .nil .nil)) (.node 4294933371 3 (.node 4294180863 3 .nil .nil) (.node 4294933375 5 .nil .nil))) (.node 4294955005 5 (.node 4294934463 3 (.node 4294934455 5 .nil .nil) (.node 4294934527 13 .nil .nil)) (.node 4294967293 9241 (.node 4294955007 3 .nil .nil) (.node 4294967295 3 .nil .nil)))) (.node 4709265631 7 (.node 4494183877 23 (.node 4459085823 3 (.node 4459085815 5 .nil .nil) (.node 4494162447 3 .nil .nil)) (.node 4494196735 5 (.node 4494196731 3 .nil .nil) (.node 4514301601 17 .nil .nil))) (.node 4745477413 179 (.node 4709265661 5233 (.node 4709265655 5 .nil .nil) (.node 4709265663 3 .nil .nil)) (.node 4746346491 3 (.node 4746346431 3 .nil .nil) (.node 4746346495 5 .nil .nil))))))))) (.node 137437867903 7 (.node 34091033671 74887 (.node 16964339451 3 (.node 8589934591 7 (.node 8521265151 3 (.node 8169917571 3 (.node 5492350417 79 (.node 5248872415 5 (.node 5207869695 3 .nil .nil) (.node 5248872447 3 .nil .nil)) (.node 8106151935 3 (.node 5492354703 3 .nil .nil) (.node 8168483935 5 .nil .nil))) (.node 8169979903 89 (.node 8169975805 5 (.node 8169975775 5 .nil .nil) (.node 8169975807 3 .nil .nil)) (.node 8521264897 3079 (.node 8482169725 5 .nil .nil) (.node 8521265023 191 .nil .nil)))) (.node 8589866743 17 (.node 8522825727 3 (.node 8522801343 3 (.node 8522760447 3 .nil .nil) (.node 8522825725 5 .nil .nil)) (.node 8588361471 3 (.node 8548958463 3 .nil .nil) (.node 8588361727 11 .nil .nil))) (.node 8589869055 3 (.node 8589868911 3 (.node 8589866751 3 .nil .nil) (.node 8589868927 761 .nil .nil)) (.node 8589910015 5 (.node 8589910011 3 .nil .nil) (.node 8589934587 3 .nil .nil))))) (.node 9492692991 3 (.node 8988393463 7 (.node 8986747645 5 (.node 8918171631 3 (.node 8918171623 223 .nil .nil) (.node 8918171647 7 .nil .nil)) (.node 8988324895 5 (.node 8986747647 3 .nil .nil) (.node 8988367755 3 .nil .nil))) (.node 9418531311 3 (.node 9028603203 3 (.node 8988393471 3 .nil .nil) (.node 9418531263 3 .nil .nil)) (.node 9490954827 3 (.node 9418531323 3 .nil .nil) (.node 9492692863 2677 .nil .nil)))) (.node 10984709407 7 (.node 10497744895 5 (.node 10415739391 131 (.node 9933027871 13 .nil .nil) (.node 10497744831 3 .nil .nil)) (.node 10497753087 3 (.node 10497753085 5 .nil .nil) (.node 10984700835 3 .nil .nil))) (.node 16339951551 3 (.node 16336967871 3 (.node 16212303871 23 .nil .nil) (.node 16339835143 113 .nil .nil)) (.node 16339951615 5 (.node 16339951611 3 .nil .nil) (.node 16339959807 3 .nil .nil)))))) (.node 17976786927 3 (.node 17179737823 59 (.node 17045602687 17 (.node 17045516835 3 (.node 17042530047 3 (.node 17042529795 3 .nil .nil) (.node 17045516833 41 .nil .nil)) (.node 17045521405 5 (.node 17045520895 5 .nil .nil) (.node 17045521407 3 .nil .nil))) (.node 17176722943 23 (.node 17045651455 5 (.node 17045651451 3 .nil .nil) (.node 17097916927 7 .nil .nil)) (.node 17179733487 3 (.node 17176723455 3 .nil .nil) (.node 17179733503 17 .nil .nil)))) (.node 17833077363 3 (.node 17179820031 3 (.node 17179738111 61 (.node 17179737855 3 .nil .nil) (.node 17179820023 29 .nil .nil)) (.node 17179869183 3 (.node 17179869175 5 .nil .nil) (.node 17833077361 11 .nil .nil))) (.node 17973495291 3 (.node 17836343263 79 (.node 17836343247 3 .nil .nil) (.node 17836343295 3 .nil .nil)) (.node 17976649791 3 (.node 17973495295 5 .nil .nil) (.node 17976735511 7 .nil .nil))))) (.node 20995489791 3 (.node 18981909655 5 (.node 18837062527 461 (.node 18057206407 47 (.node 17976786943 31 .nil .nil) (.node 18837062401 701 .nil .nil)) (.node 18837062653 17 (.node 18837062647 13 .nil .nil) (.node 18837062655 3 .nil .nil))) (.node 18985385983 151 (.node 18985385965 5 (.node 18985385727 3 .nil .nil) (.node 18985385967 3 .nil .nil)) (.node 20831478783 3 (.node 19866055743 3 .nil .nil) (.node 20995489663 59 .nil .nil)))) (.node 32679903223 11 (.node 21969418815 3 (.node 20995506175 5 (.node 20995506171 3 .nil .nil) (.node 21969401671 7 .nil .nil)) (.node 32679670287 3 (.node 32424607743 3 .nil .nil) (.node 32679826117 173 .nil .nil))) (.node 34085060095 5 (.node 32679919615 5 (.node 32679903231 3 .nil .nil) (.node 34085059591 11 .nil .nil)) (.node 34085060607 3 (.node 34085060605 5 .nil .nil) (.node 34091033667 3 .nil .nil))))))) (.node 68182083583 17 (.node 37674125295 3 (.node 34359640047 3 (.node 34353348625 5 (.node 34091205375 3 (.node 34091042811 3 (.node 34091041791 3 .nil .nil) (.node 34091042815 5 .nil .nil)) (.node 34091302911 3 (.node 34091302903 7 .nil .nil) (.node 34195833855 3 .nil .nil))) (.node 34359467007 3 (.node 34353446911 7 (.node 34353445887 3 .nil .nil) (.node 34359466975 5 .nil .nil)) (.node 34359475711 11 (.node 34359475647 3 .nil .nil) (.node 34359476223 3 .nil .nil)))) (.node 35946990591 3 (.node 35666154723 3 (.node 34359738351 3 (.node 34359640063 7 .nil .nil) (.node 34359738367 31 .nil .nil)) (.node 35672686527 3 (.node 35672686495 5 .nil .nil) (.node 35946990583 7 .nil .nil))) (.node 35953573887 3 (.node 35953471023 3 (.node 35953299583 103 .nil .nil) (.node 35953573855 5 .nil .nil)) (.node 37674124803 3 (.node 36114412815 3 .nil .nil) (.node 37674125055 3 .nil .nil))))) (.node 41991012351 3 (.node 37970771967 3 (.node 37970482273 509 (.node 37674125311 37 (.node 37674125307 3 .nil .nil) (.node 37963819311 3 .nil .nil)) (.node 37970771931 3 (.node 37970771455 5 .nil .nil) (.node 37970771935 5 .nil .nil))) (.node 41662957567 7 (.node 39938075857 317 (.node 39732111487 37 .nil .nil) (.node 41662924801 809 .nil .nil)) (.node 41990979583 7 (.node 41990979327 3 .nil .nil) (.node 41991012343 7 .nil .nil)))) (.node 65359806447 3 (.node 65359340575 5 (.node 64849215487 7 (.node 43938837631 13 .nil .nil) (.node 65347871487 3 .nil .nil)) (.node 65359806205 5 (.node 65359652235 3 .nil .nil) (.node 65359806207 3 .nil .nil))) (.node 68170120191 3 (.node 65359839231 3 (.node 65359806463 7 .nil .nil) (.node 68170119183 3 .nil .nil)) (.node 68182067335 5 (.node 68170121211 3 .nil .nil) (.node 68182067343 3 .nil .nil)))))) (.node 75941543871 3 (.node 68719476735 3 (.node 68706893823 3 (.node 68182605823 17 (.node 68182410751 7 (.node 68182085623 17 .nil .nil) (.node 68182605807 3 .nil .nil)) (.node 68706697251 3 (.node 68391667711 57839 .nil .nil) (.node 68706891775 5 .nil .nil))) (.node 68718951423 3 (.node 68718934015 5 (.node 68718933951 3 .nil .nil) (.node 68718951295 5 .nil .nil)) (.node 68719280127 3 (.node 68719280095 5 .nil .nil) (.node 68719476703 17 .nil .nil)))) (.node 71907147711 3 (.node 71893981167 3 (.node 71345372991 3 (.node 71332309447 7 .nil .nil) (.node 71345373055 5 .nil .nil)) (.node 71906599167 3 (.node 71893981183 53 .nil .nil) (.node 71906942047 67 .nil .nil))) (.node 75348250591 157 (.node 72228825631 149 (.node 71907147775 5 .nil .nil) (.node 75348249607 31 .nil .nil)) (.node 75941542911 3 (.node 75348250615 5 .nil .nil) (.node 75941543863 17 .nil .nil))))) (.node 130719612927 3 (.node 83982024703 967 (.node 83325915135 3 (.node 79464222975 3 (.node 75941543935 5 .nil .nil) (.node 79876151715 3 .nil .nil)) (.node 83981959167 3 (.node 83981958655 5 .nil .nil) (.node 83982024687 3 .nil .nil))) (.node 130719304471 7 (.node 130695742975 5 (.node 87877675263 3 .nil .nil) (.node 130718681151 3 .nil .nil)) (.node 130719612415 5 (.node 130719612411 3 .nil .nil) (.node 130719612895 5 .nil .nil)))) (.node 136364171247 3 (.node 136340242423 7 (.node 136340238367 647891 (.node 130719678463 11 .nil .nil) (.node 136340240383 34883 .nil .nil)) (.node 136364134687 11 (.node 136364134671 3 .nil .nil) (.node 136364167167 3 .nil .nil))) (.node 136783335423 3 (.node 136365211615 5 (.node 136364821503 3 .nil .nil) (.node 136365211647 3 .nil .nil)) (.node 137413783551 3 (.node 137413394503 7 .nil .nil) (.node 137413787647 19 .nil .nil)))))))) (.node 1037579500477 13 (.node 287575924671 3 (.node 175755350527 17 (.node 143813159761 17 (.node 137438953471 223 (.node 137437904895 3 (.node 137437902591 3 (.node 137437868031 3 .nil .nil) (.node 137437902847 7 .nil .nil)) (.node 137438560255 5 (.node 137438560191 3 .nil .nil) (.node 137438953407 3 .nil .nil))) (.node 142690746111 3 (.node 142689653437 89 (.node 142664618895 3 .nil .nil) (.node 142690745983 30431 .nil .nil)) (.node 143787962335 5 (.node 143787958081 11839 .nil .nil) (.node 143787962367 3 .nil .nil)))) (.node 151883087727 3 (.node 144457651263 3 (.node 143813884095 3 (.node 143813198335 5 .nil .nil) (.node 143814295551 3 .nil .nil)) (.node 150696501231 3 (.node 150696501183 3 .nil .nil) (.node 151883085823 7 .nil .nil))) (.node 167963917311 3 (.node 151883087871 3 (.node 151883087743 17 .nil .nil) (.node 159752303431 7 .nil .nil)) (.node 167964049375 5 (.node 167963918335 5 .nil .nil) (.node 167964049407 3 .nil .nil))))) (.node 274827567103 677 (.node 272680484847 3 (.node 261439224823 7 (.node 261437362303 13 (.node 261391485951 3 .nil .nil) (.node 261438608943 3 .nil .nil)) (.node 261439356927 3 (.node 261439224831 3 .nil .nil) (.node 272680480767 3 .nil .nil))) (.node 272730423231 3 (.node 272728334335 5 (.node 272728269343 23 .nil .nil) (.node 272728342495 5 .nil .nil)) (.node 273566670847 53 (.node 272730423295 5 .nil .nil) (.node 274826789007 3 .nil .nil)))) (.node 274877120383 1511 (.node 274875736063 79 (.node 274875023365 5 (.node 274827575295 3 .nil .nil) (.node 274875735807 3 .nil .nil)) (.node 274875805695 3 (.node 274875805183 7 .nil .nil) (.node 274875809791 11 .nil .nil))) (.node 285329233537 17 (.node 274877906815 5 (.node 274877120511 3 .nil .nil) (.node 274877906943 3 .nil .nil)) (.node 285379306875 3 (.node 285329237791 13 .nil .nil) (.node 287575916163 3 .nil .nil)))))) (.node 545460846463 13 (.node 317856887617 23 (.node 288915302527 347 (.node 287626396671 3 (.node 287626319523 3 (.node 287575924735 5 .nil .nil) (.node 287626392385 5 .nil .nil)) (.node 287628590847 3 (.node 287627768191 19 .nil .nil) (.node 287628591103 7 .nil .nil))) (.node 303766171647 3 (.node 301393002463 7 (.node 301393002367 233 .nil .nil) (.node 303765306661 19 .nil .nil)) (.node 303766175487 3 (.node 303766175455 5 .nil .nil) (.node 303766175743 1699 .nil .nil)))) (.node 522878449647 3 (.node 351510701055 3 (.node 335928098751 3 (.node 335927836671 3 .nil .nil) (.node 335928098815 5 .nil .nil)) (.node 522874724607 3 (.node 522782971903 2999 .nil .nil) (.node 522877217887 19 .nil .nil))) (.node 545360969695 5 (.node 522878713855 5 (.node 522878449663 768983 .nil .nil) (.node 545360961535 5 .nil .nil)) (.node 545456668671 3 (.node 545456538687 3 .nil .nil) (.node 545456684991 3 .nil .nil))))) (.node 570758613751 17 (.node 549751610367 3 (.node 549655150591 18719 (.node 549653578015 5 (.node 547133341695 3 .nil .nil) (.node 549655134207 3 .nil .nil)) (.node 549751471615 5 (.node 549750046731 3 .nil .nil) (.node 549751472127 3 .nil .nil))) (.node 549754241023 13 (.node 549751619583 3 (.node 549751611391 18583 .nil .nil) (.node 549754240767 3 .nil .nil)) (.node 549755813887 7 (.node 549755813631 3 .nil .nil) (.node 570658467075 3 .nil .nil)))) (.node 575257182207 3 (.node 575252784771 3 (.node 575151849343 263 (.node 575151832327 1087 .nil .nil) (.node 575151849471 3 .nil .nil)) (.node 575255536383 3 (.node 575252793343 3727 .nil .nil) (.node 575257181695 5 .nil .nil))) (.node 607532350975 5 (.node 607532343295 5 (.node 602786004927 3 .nil .nil) (.node 607532350911 3 .nil .nil)) (.node 671854275435 3 (.node 607532351487 3 .nil .nil) (.node 671856197631 3 .nil .nil))))))) (.node 2301028728831 3 (.node 1205572009855 5 (.node 1099310301183 3 (.node 1090913077375 5 (.node 1045756899327 3 (.node 1045754435775 3 (.node 1045565943807 3 .nil .nil) (.node 1045756899295 5 .nil .nil)) (.node 1090713585145 5 (.node 1045757427711 3 .nil .nil) (.node 1090721923071 3 .nil .nil))) (.node 1094066317177 353 (.node 1090913369983 19 (.node 1090913337343 163 .nil .nil) (.node 1090921692927 3 .nil .nil)) (.node 1099307156031 3 (.node 1094266683391 7 .nil .nil) (.node 1099310268415 5 .nil .nil)))) (.node 1141517227503 3 (.node 1099508482047 3 (.node 1099503222783 3 (.node 1099502944255 5 .nil .nil) (.node 1099508481535 5 .nil .nil)) (.node 1099511627775 3 (.node 1099511627263 7 .nil .nil) (.node 1141316934151 127 .nil .nil))) (.node 1150505569543 11 (.node 1150303698687 3 (.node 1150303664655 3 .nil .nil) (.node 1150303698943 7 .nil .nil)) (.node 1150514363391 3 (.node 1150511072767 7 .nil .nil) (.node 1150514364415 5 .nil .nil))))) (.node 2181826674687 3 (.node 2091131887615 5 (.node 1343708550871 17 (.node 1215064701823 7 (.node 1215064686591 3 .nil .nil) (.node 1215064701951 3 .nil .nil)) (.node 2074794888577 1579 (.node 1343712395263 7 .nil .nil) (.node 2075159000955 3 .nil .nil))) (.node 2091514855423 7 (.node 2091513798591 3 (.node 2091508871551 11 .nil .nil) (.node 2091513798655 5 .nil .nil)) (.node 2181443846143 2393 (.node 2181427170291 3 .nil .nil) (.node 2181826154751 3 .nil .nil)))) (.node 2199016964095 5 (.node 2198614312063 13 (.node 2181843385855 5 (.node 2181826739967 3 .nil .nil) (.node 2188533366783 3 .nil .nil)) (.node 2198620602367 7 (.node 2198620536831 3 .nil .nil) (.node 2199016963071 3 .nil .nil))) (.node 2300607329311 47 (.node 2199023255551 13367 (.node 2199023254527 3 .nil .nil) (.node 2282633868303 3 .nil .nil)) (.node 2301022145535 3 (.node 2300607397375 5 .nil .nil) (.node 2301028726783 326147 .nil .nil)))))) (.node 8796093018111 3 (.node 4398033928191 3 (.node 4362887692287 3 (.node 2687417101743 3 (.node 2430129403647 3 (.node 2430129373183 19 .nil .nil) (.node 2430129403903 277 .nil .nil)) (.node 4183027597311 3 (.node 2687424790527 3 .nil .nil) (.node 4183029710847 3 .nil .nil))) (.node 4363686771711 3 (.node 4363653349375 5 (.node 4363652309503 2293 .nil .nil) (.node 4363653479935 5 .nil .nil)) (.node 4397241204735 3 (.node 4397241073663 401 .nil .nil) (.node 4398033926143 11 .nil .nil)))) (.node 4860258807807 3 (.node 4602057453567 3 (.node 4398046511103 3 (.node 4398046509055 5 .nil .nil) (.node 4601214658623 3 .nil .nil)) (.node 4860258746367 3 (.node 4602057457663 23 .nil .nil) (.node 4860258807295 5 .nil .nil))) (.node 8727306959871 3 (.node 5374849581055 5 (.node 5374834203487 7 .nil .nil) (.node 8727304619007 3 .nil .nil)) (.node 8794482147327 3 (.node 8727373543423 17 .nil .nil) (.node 8796067852287 3 .nil .nil))))) (.node 35184372088831 7 (.node 10749699162111 3 (.node 9204114907135 5 (.node 9202429317247 23 (.node 8796093022207 431 .nil .nil) (.node 9204088577857 1231 .nil .nil)) (.node 9720517492735 5 (.node 9204114915327 3 .nil .nil) (.node 9720517614591 3 .nil .nil))) (.node 17592135704575 5 (.node 17454613919743 7 (.node 17454609238015 5 .nil .nil) (.node 17588964294655 5 .nil .nil)) (.node 18408229830655 5 (.node 17592186044415 3 .nil .nil) (.node 19441035229183 17 .nil .nil)))) (.node 9007199254740991 6361 (.node 562949953421311 127 (.node 140737488355327 2351 (.node 70368744177663 3 .nil .nil) (.node 281474976710655 3 .nil .nil)) (.node 2251799813685247 7 (.node 1125899906842623 3 .nil .nil) (.node 4503599627370495 3 .nil .nil))) (.node 144115188075855871 7 (.node 36028797018963967 23 (.node 18014398509481983 3 .nil .nil) (.node 72057594037927935 3 .nil .nil)) (.node 576460752303423487 179951 (.node 288230376151711743 3 .nil .nil) (.node 1152921504606846975 3 .nil .nil))))))))))


private def CompositeReceipt (n : ℕ) : Prop :=
  n < 2 ∨ let d := divisors.lookup n; 1 < d ∧ d < n ∧ n % d = 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private instance (n : ℕ) : Decidable (CompositeReceipt n) := by
  unfold CompositeReceipt
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private theorem receipt_not_prime {n : ℕ} (h : CompositeReceipt n) : ¬ n.Prime := by
  intro hp
  rcases h with h | ⟨hlo, hhi, hmod⟩
  · have := hp.two_le
    omega
  · have hd : divisors.lookup n ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hd with heq | heq <;> omega

private structure CertRow where
  depth : ℕ
  lower : ℕ
  denom : ℕ
  support : Finset ℕ
  cutoff : ℕ
  horizon : ℕ
  exponent : ℕ
  cost : ℕ → ℚ
  rate : ℚ
  nextIndices : Finset ℕ

private def row0 : CertRow :=
  ⟨45, 67, 16777216, {5,11,13,61,67}, 110, 1024, 7, (fun f => if f = 5 then ((65 : ℚ) / 24893) else (if f = 11 then ((2 : ℚ) / 1023) else (if f = 13 then ((2 : ℚ) / 1023) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((2 : ℚ) / 1023) else (0)))))), ((2 : ℚ) / 1023), {1,251,254}⟩

private def row1 : CertRow :=
  ⟨44, 79, 268435456, {11,13,61,67,79}, 128, 1024, 13, (fun f => if f = 11 then ((2 : ℚ) / 1023) else (if f = 13 then ((2 : ℚ) / 1023) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((2 : ℚ) / 1023) else (if f = 79 then ((1 : ℚ) / 78) else (0)))))), ((2 : ℚ) / 1023), {2,250}⟩

private def row2 : CertRow :=
  ⟨43, 103, 2147483648, {11,61,67,79,103}, 128, 4096, 13, (fun f => if f = 11 then ((2 : ℚ) / 4095) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 79 then ((1 : ℚ) / 78) else (if f = 103 then ((1 : ℚ) / 411) else (0)))))), ((2 : ℚ) / 4095), {3}⟩

private def row3 : CertRow :=
  ⟨42, 127, 274877906944, {11,61,67,79,103,127}, 158, 5056, 13, (fun f => if f = 11 then ((2 : ℚ) / 5055) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 79 then ((1 : ℚ) / 315) else (if f = 103 then ((1 : ℚ) / 411) else (if f = 127 then ((2 : ℚ) / 5055) else (0))))))), ((2 : ℚ) / 5055), {4}⟩

private def row4 : CertRow :=
  ⟨41, 157, 549755813888, {11,61,67,103,127,157}, 488, 3904, 13, (fun f => if f = 11 then ((2 : ℚ) / 3903) else (if f = 61 then ((1 : ℚ) / 975) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 103 then ((1 : ℚ) / 411) else (if f = 127 then ((2 : ℚ) / 3903) else (if f = 157 then ((2 : ℚ) / 3903) else (0))))))), ((2 : ℚ) / 3903), {5,249}⟩

private def row5 : CertRow :=
  ⟨40, 313, 1099511627776, {11,61,67,103,127,313}, 824, 6592, 13, (fun f => if f = 11 then ((2 : ℚ) / 6591) else (if f = 61 then ((1 : ℚ) / 975) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 103 then ((2 : ℚ) / 6591) else (if f = 127 then ((2 : ℚ) / 6591) else (if f = 313 then ((1 : ℚ) / 1251) else (0))))))), ((2 : ℚ) / 6591), {6,248}⟩

private def row6 : CertRow :=
  ⟨39, 487, 8796093022208, {11,67,103,127,313,487}, 824, 105472, 13, (fun f => if f = 11 then ((2 : ℚ) / 105471) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 103 then ((1 : ℚ) / 6591) else (if f = 127 then ((2 : ℚ) / 105471) else (if f = 313 then ((1 : ℚ) / 1251) else (if f = 487 then ((1 : ℚ) / 7791) else (0))))))), ((2 : ℚ) / 105471), {7}⟩

private def row7 : CertRow :=
  ⟨38, 823, 70368744177664, {11,67,127,313,487,823}, 2504, 20032, 13, (fun f => if f = 11 then ((2 : ℚ) / 20031) else (if f = 67 then ((2 : ℚ) / 20031) else (if f = 127 then ((2 : ℚ) / 20031) else (if f = 313 then ((2 : ℚ) / 20031) else (if f = 487 then ((1 : ℚ) / 7791) else (if f = 823 then ((2 : ℚ) / 20031) else (0))))))), ((2 : ℚ) / 20031), {8,247}⟩

private def row8 : CertRow :=
  ⟨37, 2143, 2251799813685248, {11,127,313,487,823,2143}, 2504, 80128, 13, (fun f => if f = 11 then ((2 : ℚ) / 80127) else (if f = 127 then ((2 : ℚ) / 80127) else (if f = 313 then ((1 : ℚ) / 20031) else (if f = 487 then ((1 : ℚ) / 7791) else (if f = 823 then ((2 : ℚ) / 80127) else (if f = 2143 then ((2 : ℚ) / 80127) else (0))))))), ((2 : ℚ) / 80127), {9}⟩

private def row9 : CertRow :=
  ⟨36, 2503, 18014398509481984, {11,127,487,823,2143,2503}, 8192, 262144, 17, (fun f => if f = 11 then ((1624417 : ℚ) / 119603068928) else (if f = 127 then ((2 : ℚ) / 262143) else (if f = 487 then ((1 : ℚ) / 7791) else (if f = 823 then ((2 : ℚ) / 262143) else (if f = 2143 then ((2 : ℚ) / 262143) else (if f = 2503 then ((1 : ℚ) / 10011) else (0))))))), ((2 : ℚ) / 262143), {10}⟩

private def row10 : CertRow :=
  ⟨35, 8191, 147573952589676412928, {11,127,487,823,2143,2503,8191}, 16382, 524224, 17, (fun f => if f = 11 then ((3836927 : ℚ) / 196570632288) else (if f = 127 then ((2 : ℚ) / 524223) else (if f = 487 then ((2 : ℚ) / 524223) else (if f = 823 then ((2 : ℚ) / 524223) else (if f = 2143 then ((2 : ℚ) / 524223) else (if f = 2503 then ((1 : ℚ) / 10011) else (if f = 8191 then ((1 : ℚ) / 131055) else (0)))))))), ((2 : ℚ) / 524223), {11,245}⟩

private def row11 : CertRow :=
  ⟨34, 15583, 4722366482869645213696, {11,127,823,2143,2503,8191,15583}, 20024, 160192, 17, (fun f => if f = 11 then ((2 : ℚ) / 160191) else (if f = 127 then ((2 : ℚ) / 160191) else (if f = 823 then ((2 : ℚ) / 160191) else (if f = 2143 then ((2 : ℚ) / 160191) else (if f = 2503 then ((2 : ℚ) / 160191) else (if f = 8191 then ((2 : ℚ) / 160191) else (if f = 15583 then ((2 : ℚ) / 160191) else (0)))))))), ((2 : ℚ) / 160191), {12,244}⟩

private def row12 : CertRow :=
  ⟨33, 16381, 9444732965739290427392, {11,127,823,2143,2503,15583,16381}, 20024, 640768, 17, (fun f => if f = 11 then ((182159 : ℚ) / 10069653405) else (if f = 127 then ((2 : ℚ) / 640767) else (if f = 823 then ((2 : ℚ) / 640767) else (if f = 2143 then ((2 : ℚ) / 640767) else (if f = 2503 then ((2 : ℚ) / 640767) else (if f = 15583 then ((2 : ℚ) / 640767) else (if f = 16381 then ((2 : ℚ) / 640767) else (0)))))))), ((2 : ℚ) / 640767), {13}⟩

private def row13 : CertRow :=
  ⟨32, 20023, 75557863725914323419136, {11,127,823,2143,15583,16381,20023}, 262144, 2097152, 19, (fun f => if f = 11 then ((2964355 : ℚ) / 1627723399168) else (if f = 127 then ((2000001 : ℚ) / 2097152000000) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 2143 then ((2000001 : ℚ) / 2097152000000) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2000001 : ℚ) / 2097152000000) else (if f = 20023 then ((2000001 : ℚ) / 2097152000000) else (0)))))))), ((2000001 : ℚ) / 2097152000000), {14,23,241,243}⟩

private def row14 : CertRow :=
  ⟨31, 94291, 302231454903657293676544, {127,823,15583,16381,20023,94291}, 160184, 5125888, 19, (fun f => if f = 127 then ((2 : ℚ) / 5125887) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 5125887) else (if f = 20023 then ((3844415 : ℚ) / 4926506334464) else (if f = 94291 then ((2 : ℚ) / 5125887) else (0))))))), ((2 : ℚ) / 5125887), {15,20}⟩

private def row15 : CertRow :=
  ⟨30, 131071, 39614081257132168796771975168, {127,823,15583,16381,20023,94291,131071}, 524288, 4194304, 31, (fun f => if f = 127 then ((2 : ℚ) / 4194303) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 4194303) else (if f = 20023 then ((1 : ℚ) / 1281471) else (if f = 94291 then ((2 : ℚ) / 4194303) else (if f = 131071 then ((1 : ℚ) / 2097135) else (0)))))))), ((2 : ℚ) / 4194303), {16,17}⟩

private def row16 : CertRow :=
  ⟨29, 160183, 316912650057057350374175801344, {127,823,15583,16381,94291,131071,160183}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row17 : CertRow :=
  ⟨29, 524287, 20769187434139310514121985316880384, {127,823,15583,16381,20023,94291,131071,524287}, 1048574, 33554368, 31, (fun f => if f = 127 then ((2 : ℚ) / 33554367) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((62411 : ℚ) / 1046891038730) else (if f = 20023 then ((6380207 : ℚ) / 8176050244496) else (if f = 94291 then ((2 : ℚ) / 33554367) else (if f = 131071 then ((12744207 : ℚ) / 26726322546944) else (if f = 524287 then ((1 : ℚ) / 8388591) else (0))))))))), ((2 : ℚ) / 33554367), {18}⟩

private def row18 : CertRow :=
  ⟨28, 1048573, 41538374868278621028243970633760768, {127,823,15583,16381,20023,94291,131071,1048573}, 1685504, 13484032, 31, (fun f => if f = 127 then ((2 : ℚ) / 13484031) else (if f = 823 then ((2 : ℚ) / 13484031) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 13484031) else (if f = 20023 then ((1 : ℚ) / 1281471) else (if f = 94291 then ((2 : ℚ) / 13484031) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 1048573 then ((2 : ℚ) / 13484031) else (0))))))))), ((2 : ℚ) / 13484031), {19}⟩

private def row19 : CertRow :=
  ⟨27, 1685503, 85070591730234615865843651857942052864, {127,15583,16381,20023,94291,131071,1048573,1685503}, 1685504, 53936128, 31, (fun f => if f = 127 then ((2 : ℚ) / 53936127) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((1 : ℚ) / 16774143) else (if f = 20023 then ((1 : ℚ) / 1281471) else (if f = 94291 then ((2 : ℚ) / 53936127) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 1048573 then ((2 : ℚ) / 53936127) else (if f = 1685503 then ((2 : ℚ) / 53936127) else (0))))))))), ((2 : ℚ) / 53936127), ∅⟩

private def row20 : CertRow :=
  ⟨30, 160183, 2417851639229258349412352, {127,823,15583,16381,94291,160183}, 524288, 4194304, 31, (fun f => if f = 127 then ((2 : ℚ) / 4194303) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 4194303) else (if f = 94291 then ((2 : ℚ) / 4194303) else (if f = 160183 then ((1 : ℚ) / 640731) else (0))))))), ((2 : ℚ) / 4194303), {21}⟩

private def row21 : CertRow :=
  ⟨29, 524287, 1267650600228229401496703205376, {127,823,15583,16381,94291,160183,524287}, 1048574, 8388592, 31, (fun f => if f = 127 then ((2 : ℚ) / 8388591) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 8388591) else (if f = 94291 then ((2 : ℚ) / 8388591) else (if f = 160183 then ((1 : ℚ) / 640731) else (if f = 524287 then ((2 : ℚ) / 8388591) else (0)))))))), ((2 : ℚ) / 8388591), {22}⟩

private def row22 : CertRow :=
  ⟨28, 1048573, 2535301200456458802993406410752, {127,823,15583,16381,94291,160183,1048573}, 1048574, 33554368, 31, (fun f => if f = 127 then ((2 : ℚ) / 33554367) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((62411 : ℚ) / 1046891038730) else (if f = 94291 then ((2 : ℚ) / 33554367) else (if f = 160183 then ((1 : ℚ) / 640731) else (if f = 1048573 then ((2 : ℚ) / 33554367) else (0)))))))), ((2 : ℚ) / 33554367), ∅⟩

private def row23 : CertRow :=
  ⟨31, 131071, 9903520314283042199192993792, {11,127,823,2143,15583,16381,20023,131071}, 160184, 5125888, 19, (fun f => if f = 11 then ((11714011 : ℚ) / 4912225610496) else (if f = 127 then ((2 : ℚ) / 5125887) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 2143 then ((2 : ℚ) / 5125887) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 5125887) else (if f = 20023 then ((3844415 : ℚ) / 4926506334464) else (if f = 131071 then ((1 : ℚ) / 2097135) else (0))))))))), ((2 : ℚ) / 5125887), {24,238}⟩

private def row24 : CertRow :=
  ⟨30, 144847, 158456325028528675187087900672, {127,2143,15583,16381,20023,131071,144847}, 160184, 5125888, 19, (fun f => if f = 127 then ((2 : ℚ) / 5125887) else (if f = 2143 then ((2 : ℚ) / 5125887) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 5125887) else (if f = 20023 then ((3844415 : ℚ) / 4926506334464) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 144847 then ((2 : ℚ) / 5125887) else (0)))))))), ((2 : ℚ) / 5125887), {25}⟩

private def row25 : CertRow :=
  ⟨29, 160183, 1267650600228229401496703205376, {127,2143,15583,16381,131071,144847,160183}, 524288, 67108864, 31, (fun f => if f = 127 then ((2 : ℚ) / 67108863) else (if f = 2143 then ((2 : ℚ) / 67108863) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((3161083 : ℚ) / 53024458276864) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 144847 then ((2 : ℚ) / 67108863) else (if f = 160183 then ((1 : ℚ) / 640731) else (0)))))))), ((2 : ℚ) / 67108863), {26}⟩

private def row26 : CertRow :=
  ⟨28, 524287, 664613997892457936451903530140172288, {127,2143,15583,16381,131071,144847,160183,524287}, 1994624, 15956992, 31, (fun f => if f = 127 then ((2 : ℚ) / 15956991) else (if f = 2143 then ((2 : ℚ) / 15956991) else (if f = 15583 then ((2 : ℚ) / 15956991) else (if f = 16381 then ((2 : ℚ) / 15956991) else (if f = 131071 then ((5018383 : ℚ) / 10524226632704) else (if f = 144847 then ((2 : ℚ) / 15956991) else (if f = 160183 then ((2 : ℚ) / 15956991) else (if f = 524287 then ((2 : ℚ) / 15956991) else (0))))))))), ((2 : ℚ) / 15956991), {27,233,237}⟩

private def row27 : CertRow :=
  ⟨27, 1048573, 1329227995784915872903807060280344576, {127,2143,15583,16381,131071,144847,160183,1048573}, 1994624, 63827968, 31, (fun f => if f = 127 then ((2 : ℚ) / 63827967) else (if f = 2143 then ((2 : ℚ) / 63827967) else (if f = 15583 then ((2 : ℚ) / 63827967) else (if f = 16381 then ((733183 : ℚ) / 12298516487168) else (if f = 131071 then ((20975375 : ℚ) / 43988193050624) else (if f = 144847 then ((2 : ℚ) / 63827967) else (if f = 160183 then ((2 : ℚ) / 63827967) else (if f = 1048573 then ((2 : ℚ) / 63827967) else (0))))))))), ((2 : ℚ) / 63827967), {28,167}⟩

private def row28 : CertRow :=
  ⟨26, 1281463, 10633823966279326983230456482242756608, {127,2143,15583,16381,131071,144847,1048573,1281463}, 134217728, 4294967296, 31, (fun f => if f = 127 then ((20212177 : ℚ) / 1697828489396224) else (if f = 2143 then ((3407635 : ℚ) / 1914322758402048) else (if f = 15583 then ((2 : ℚ) / 4294967295) else (if f = 16381 then ((2 : ℚ) / 4294967295) else (if f = 131071 then ((2 : ℚ) / 4294967295) else (if f = 144847 then ((110581 : ℚ) / 65606967623680) else (if f = 1048573 then ((3843527 : ℚ) / 4126943880413184) else (if f = 1281463 then ((44582887 : ℚ) / 3656404443332608) else (0))))))))), ((2 : ℚ) / 4294967295), {29,30,31,54,103,130,166}⟩

private def row29 : CertRow :=
  ⟨25, 1994623, 1361129467683753853853498429727072845824, {127,2143,16381,131071,144847,1048573,1281463,1994623}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row30 : CertRow :=
  ⟨25, 4194271, 340282366920938463463374607431768211456, {127,2143,15583,16381,144847,1048573,1281463,4194271}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row31 : CertRow :=
  ⟨25, 33292033, 21267647932558653966460912964485513216, {2143,15583,16381,144847,1048573,1281463,33292033}, 268435456, 8589934592, 31, (fun f => if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 8589934591) else (if f = 16381 then ((2 : ℚ) / 8589934591) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((3843527 : ℚ) / 4126943880413184) else (if f = 1281463 then ((2 : ℚ) / 8589934591) else (if f = 33292033 then ((2 : ℚ) / 8589934591) else (0)))))))), ((2 : ℚ) / 8589934591), {32,33,34}⟩

private def row32 : CertRow :=
  ⟨24, 33548287, 43556142965880123323311949751266331066368, {2143,15583,144847,1048573,1281463,33292033,33548287}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row33 : CertRow :=
  ⟨24, 74161663, 10889035741470030830827987437816582766592, {2143,15583,16381,1048573,1281463,33292033,74161663}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row34 : CertRow :=
  ⟨24, 164027263, 2722258935367507707706996859454145691648, {2143,15583,16381,144847,1048573,33292033,164027263}, 2147483648, 17179869184, 61, (fun f => if f = 2143 then ((4228831787 : ℚ) / 12865929075379454571) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 16381 then ((2 : ℚ) / 17179869183) else (if f = 144847 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 33292033 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {35,39,50,53}⟩

private def row35 : CertRow :=
  ⟨23, 1123549183, 1427247692705959881058285969449495136382746624, {15583,16381,144847,1048573,33292033,164027263,1123549183}, 2147483648, 68719476736, 61, (fun f => if f = 15583 then ((1716454333 : ℚ) / 53460375406267951485) else (if f = 16381 then ((2 : ℚ) / 68719476735) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 33292033 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 1123549183 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {36,37,38}⟩

private def row36 : CertRow :=
  ⟨22, 1186586623, 11692013098647223345629478661730264157247460343808, {15583,16381,1048573,33292033,164027263,1123549183,1186586623}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row37 : CertRow :=
  ⟨22, 2147477503, 2923003274661805836407369665432566039311865085952, {15583,16381,144847,33292033,164027263,1123549183,2147477503}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row38 : CertRow :=
  ⟨22, 2147483647, 3064991081731777716716694054300618367237478244367204352, {15583,16381,144847,1048573,33292033,164027263,1123549183,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row39 : CertRow :=
  ⟨23, 1186586623, 22300745198530623141535718272648361505980416, {2143,15583,16381,1048573,33292033,164027263,1186586623}, 4493373824, 143787962368, 61, (fun f => if f = 2143 then ((2 : ℚ) / 143787962367) else (if f = 15583 then ((414621 : ℚ) / 8765493920906240) else (if f = 16381 then ((2 : ℚ) / 143787962367) else (if f = 1048573 then ((2 : ℚ) / 143787962367) else (if f = 33292033 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 1186586623 then ((1 : ℚ) / 4746346491) else (0)))))))), ((2 : ℚ) / 143787962367), {40,45,49}⟩

private def row40 : CertRow :=
  ⟨22, 2147477503, 45671926166590716193865151022383844364247891968, {2143,15583,16381,33292033,164027263,1186586623,2147477503}, 34359738368, 4398046511104, 61, (fun f => if f = 2143 then ((2 : ℚ) / 4398046511103) else (if f = 15583 then ((2 : ℚ) / 4398046511103) else (if f = 16381 then ((2 : ℚ) / 4398046511103) else (if f = 33292033 then ((2 : ℚ) / 4398046511103) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 1186586623 then ((2 : ℚ) / 4398046511103) else (if f = 2147477503 then ((2 : ℚ) / 4398046511103) else (0)))))))), ((2 : ℚ) / 4398046511103), {41,42,43,44}⟩

private def row41 : CertRow :=
  ⟨21, 2147483647, 98079714615416886934934209737619787751599303819750539264, {2143,15583,16381,33292033,164027263,1186586623,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row42 : CertRow :=
  ⟨21, 4493373823, 5846006549323611672814739330865132078623730171904, {15583,33292033,164027263,1186586623,2147477503,4493373823}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row43 : CertRow :=
  ⟨21, 9492692983, 365375409332725729550921208179070754913983135744, {2143,15583,16381,33292033,164027263,2147477503,9492692983}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row44 : CertRow :=
  ⟨21, 32673935743, 5846006549323611672814739330865132078623730171904, {2143,33292033,164027263,1186586623,2147477503,32673935743}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row45 : CertRow :=
  ⟨22, 2147483647, 47890485652059026823698344598447161988085597568237568, {2143,15583,16381,1048573,33292033,164027263,1186586623,2147483647}, 34359738368, 4398046511104, 61, (fun f => if f = 2143 then ((2 : ℚ) / 4398046511103) else (if f = 15583 then ((2 : ℚ) / 4398046511103) else (if f = 16381 then ((2 : ℚ) / 4398046511103) else (if f = 1048573 then ((2 : ℚ) / 4398046511103) else (if f = 33292033 then ((2 : ℚ) / 4398046511103) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 1186586623 then ((2 : ℚ) / 4398046511103) else (if f = 2147483647 then ((2 : ℚ) / 4398046511103) else (0))))))))), ((2 : ℚ) / 4398046511103), {46,47,48}⟩

private def row46 : CertRow :=
  ⟨21, 4493373823, 6129982163463555433433388108601236734474956488734408704, {15583,1048573,33292033,164027263,1186586623,2147483647,4493373823}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row47 : CertRow :=
  ⟨21, 9492692983, 383123885216472214589586756787577295904684780545900544, {2143,15583,16381,1048573,33292033,164027263,2147483647,9492692983}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row48 : CertRow :=
  ⟨21, 32673935743, 6129982163463555433433388108601236734474956488734408704, {2143,1048573,33292033,164027263,1186586623,2147483647,32673935743}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row49 : CertRow :=
  ⟨22, 4493373823, 2854495385411919762116571938898990272765493248, {15583,1048573,33292033,164027263,1186586623,4493373823}, 4493373824, 2300607397888, 61, (fun f => if f = 15583 then ((2 : ℚ) / 2300607397887) else (if f = 1048573 then ((2 : ℚ) / 2300607397887) else (if f = 33292033 then ((2 : ℚ) / 2300607397887) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 1186586623 then ((1 : ℚ) / 4746346491) else (if f = 4493373823 then ((2 : ℚ) / 2300607397887) else (0))))))), ((2 : ℚ) / 2300607397887), ∅⟩

private def row50 : CertRow :=
  ⟨23, 2147477503, 5575186299632655785383929568162090376495104, {2143,15583,16381,144847,33292033,164027263,2147477503}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((58889581425061315 : ℚ) / 142592268531269633140850688) else (if f = 15583 then ((30176928225168835 : ℚ) / 1036871358551461448141242368) else (if f = 16381 then ((2037763 : ℚ) / 63467796884881408) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 33292033 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {51}⟩

private def row51 : CertRow :=
  ⟨22, 2147483647, 11972621413014756705924586149611790497021399392059392, {2143,15583,16381,144847,33292033,164027263,2147477503,2147483647}, 4493373824, 143787962368, 61, (fun f => if f = 2143 then ((2 : ℚ) / 143787962367) else (if f = 15583 then ((414621 : ℚ) / 8765493920906240) else (if f = 16381 then ((2 : ℚ) / 143787962367) else (if f = 144847 then ((2 : ℚ) / 143787962367) else (if f = 33292033 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 2147477503 then ((2 : ℚ) / 143787962367) else (if f = 2147483647 then ((2 : ℚ) / 143787962367) else (0))))))))), ((2 : ℚ) / 143787962367), {52}⟩

private def row52 : CertRow :=
  ⟨21, 4493373823, 1532495540865888858358347027150309183618739122183602176, {15583,144847,33292033,164027263,2147477503,2147483647,4493373823}, 4493373824, 143787962368, 61, (fun f => if f = 15583 then ((2 : ℚ) / 143787962367) else (if f = 144847 then ((2 : ℚ) / 143787962367) else (if f = 33292033 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 2147477503 then ((2 : ℚ) / 143787962367) else (if f = 2147483647 then ((2 : ℚ) / 143787962367) else (if f = 4493373823 then ((2 : ℚ) / 143787962367) else (0)))))))), ((2 : ℚ) / 143787962367), ∅⟩

private def row53 : CertRow :=
  ⟨23, 2147483647, 5846006549323611672814739330865132078623730171904, {2143,15583,16381,144847,1048573,33292033,164027263,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((58889581425061315 : ℚ) / 142592268531269633140850688) else (if f = 15583 then ((30176928225168835 : ℚ) / 1036871358551461448141242368) else (if f = 16381 then ((2037763 : ℚ) / 63467796884881408) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 33292033 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row54 : CertRow :=
  ⟨25, 33548287, 21778071482940061661655974875633165533184, {127,2143,15583,131071,144847,1048573,1281463,33548287}, 1073741824, 8589934592, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 8589934591) else (if f = 131071 then ((2 : ℚ) / 8589934591) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((3843527 : ℚ) / 4126943880413184) else (if f = 1281463 then ((2 : ℚ) / 8589934591) else (if f = 33548287 then ((2 : ℚ) / 8589934591) else (0))))))))), ((2 : ℚ) / 8589934591), {55,56,57,63,101,102}⟩

private def row55 : CertRow :=
  ⟨24, 67108351, 11150372599265311570767859136324180752990208, {127,2143,15583,144847,1048573,1281463,33548287,67108351}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row56 : CertRow :=
  ⟨24, 74161663, 11150372599265311570767859136324180752990208, {127,2143,15583,131071,1048573,1281463,33548287,74161663}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row57 : CertRow :=
  ⟨24, 147164551, 174224571863520493293247799005065324265472, {2143,15583,131071,1048573,1281463,33548287,147164551}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 1281463 then ((2 : ℚ) / 68719476735) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 147164551 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {58,59,60,62}⟩

private def row58 : CertRow :=
  ⟨23, 164027263, 22300745198530623141535718272648361505980416, {2143,15583,131071,1048573,33548287,147164551,164027263}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row59 : CertRow :=
  ⟨23, 1123549183, 91343852333181432387730302044767688728495783936, {15583,131071,1048573,1281463,33548287,147164551,1123549183}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row60 : CertRow :=
  ⟨23, 2147477503, 356811923176489970264571492362373784095686656, {2143,15583,131071,1281463,33548287,147164551,2147477503}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 1281463 then ((2 : ℚ) / 68719476735) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 147164551 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {61}⟩

private def row61 : CertRow :=
  ⟨22, 2147483647, 766247770432944429179173513575154591809369561091801088, {2143,15583,131071,1281463,33548287,147164551,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row62 : CertRow :=
  ⟨23, 2147483647, 374144419156711147060143317175368453031918731001856, {2143,15583,131071,1048573,1281463,33548287,147164551,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 1281463 then ((2 : ℚ) / 68719476735) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 147164551 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row63 : CertRow :=
  ⟨24, 164027263, 2787593149816327892691964784081045188247552, {127,2143,15583,131071,144847,1048573,33548287,164027263}, 2147483648, 68719476736, 61, (fun f => if f = 127 then ((3295405 : ℚ) / 4017387854626816) else (if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), {64,65,66,80,97,100}⟩

private def row64 : CertRow :=
  ⟨23, 557385727, 5708990770823839524233143877797980545530986496, {15583,131071,144847,1048573,33548287,164027263,557385727}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row65 : CertRow :=
  ⟨23, 588658207, 89202980794122492566142873090593446023921664, {2143,15583,131071,1048573,33548287,164027263,588658207}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row66 : CertRow :=
  ⟨23, 1123549183, 1461501637330902918203684832716283019655932542976, {127,15583,131071,144847,1048573,33548287,164027263,1123549183}, 2354632832, 301393002496, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 15583 then ((2 : ℚ) / 301393002495) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 144847 then ((2 : ℚ) / 301393002495) else (if f = 1048573 then ((2 : ℚ) / 301393002495) else (if f = 33548287 then ((2 : ℚ) / 301393002495) else (if f = 164027263 then ((2 : ℚ) / 301393002495) else (if f = 1123549183 then ((1532517 : ℚ) / 110198926288617472) else (0))))))))), ((2 : ℚ) / 301393002495), {67,68,74,79}⟩

private def row67 : CertRow :=
  ⟨22, 1186586623, 11972621413014756705924586149611790497021399392059392, {127,15583,131071,1048573,33548287,164027263,1123549183,1186586623}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row68 : CertRow :=
  ⟨22, 2147477503, 2993155353253689176481146537402947624255349848014848, {127,15583,131071,144847,33548287,164027263,1123549183,2147477503}, 17179869184, 137438953472, 61, (fun f => if f = 127 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((2 : ℚ) / 137438953471) else (if f = 33548287 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1123549183 then ((2 : ℚ) / 137438953471) else (if f = 2147477503 then ((2 : ℚ) / 137438953471) else (0))))))))), ((2 : ℚ) / 137438953471), {69,70,71,72,73}⟩

private def row69 : CertRow :=
  ⟨21, 2147483647, 6427752177035961102167848369364650410088811975131171341205504, {127,15583,131071,144847,33548287,164027263,1123549183,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row70 : CertRow :=
  ⟨21, 2354632831, 383123885216472214589586756787577295904684780545900544, {15583,131071,33548287,164027263,1123549183,2147477503,2354632831}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row71 : CertRow :=
  ⟨21, 4261412863, 100433627766186892221372630771322662657637687111424552206336, {15583,131071,144847,33548287,164027263,1123549183,2147477503,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row72 : CertRow :=
  ⟨21, 8522760703, 1532495540865888858358347027150309183618739122183602176, {15583,144847,33548287,164027263,1123549183,2147477503,8522760703}, 8522760704, 272728342528, 61, (fun f => if f = 15583 then ((2 : ℚ) / 272728342527) else (if f = 144847 then ((2 : ℚ) / 272728342527) else (if f = 33548287 then ((2 : ℚ) / 272728342527) else (if f = 164027263 then ((2 : ℚ) / 272728342527) else (if f = 1123549183 then ((3298695 : ℚ) / 237199748618534912) else (if f = 2147477503 then ((2 : ℚ) / 272728342527) else (if f = 8522760703 then ((2 : ℚ) / 272728342527) else (0)))))))), ((2 : ℚ) / 272728342527), ∅⟩

private def row73 : CertRow :=
  ⟨21, 9418531327, 1532495540865888858358347027150309183618739122183602176, {15583,131071,33548287,164027263,1123549183,2147477503,9418531327}, 9418531328, 301393002496, 61, (fun f => if f = 15583 then ((2 : ℚ) / 301393002495) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 33548287 then ((2 : ℚ) / 301393002495) else (if f = 164027263 then ((2 : ℚ) / 301393002495) else (if f = 1123549183 then ((1532517 : ℚ) / 110198926288617472) else (if f = 2147477503 then ((2 : ℚ) / 301393002495) else (if f = 9418531327 then ((2 : ℚ) / 301393002495) else (0)))))))), ((2 : ℚ) / 301393002495), ∅⟩

private def row74 : CertRow :=
  ⟨22, 2147483647, 3138550867693340381917894711603833208051177722232017256448, {127,15583,131071,144847,1048573,33548287,164027263,1123549183,2147483647}, 17179869184, 137438953472, 61, (fun f => if f = 127 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((2 : ℚ) / 137438953471) else (if f = 1048573 then ((2 : ℚ) / 137438953471) else (if f = 33548287 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1123549183 then ((2 : ℚ) / 137438953471) else (if f = 2147483647 then ((2 : ℚ) / 137438953471) else (0)))))))))), ((2 : ℚ) / 137438953471), {75,76,77,78}⟩

private def row75 : CertRow :=
  ⟨21, 2354632831, 401734511064747568885490523085290650630550748445698208825344, {15583,131071,1048573,33548287,164027263,1123549183,2147483647,2354632831}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row76 : CertRow :=
  ⟨21, 4261412863, 105312291668557186697918027683670432318895095400549111254310977536, {15583,131071,144847,1048573,33548287,164027263,1123549183,2147483647,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row77 : CertRow :=
  ⟨21, 8522760703, 1606938044258990275541962092341162602522202993782792835301376, {15583,144847,1048573,33548287,164027263,1123549183,2147483647,8522760703}, 8522760704, 1090913370112, 61, (fun f => if f = 15583 then ((2 : ℚ) / 1090913370111) else (if f = 144847 then ((2 : ℚ) / 1090913370111) else (if f = 1048573 then ((2 : ℚ) / 1090913370111) else (if f = 33548287 then ((2 : ℚ) / 1090913370111) else (if f = 164027263 then ((719275 : ℚ) / 120812246623854592) else (if f = 1123549183 then ((3298695 : ℚ) / 237199748618534912) else (if f = 2147483647 then ((2 : ℚ) / 1090913370111) else (if f = 8522760703 then ((2 : ℚ) / 1090913370111) else (0))))))))), ((2 : ℚ) / 1090913370111), ∅⟩

private def row78 : CertRow :=
  ⟨21, 9418531327, 1606938044258990275541962092341162602522202993782792835301376, {15583,131071,1048573,33548287,164027263,1123549183,2147483647,9418531327}, 9418531328, 1205572009984, 61, (fun f => if f = 15583 then ((2 : ℚ) / 1205572009983) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 1205572009983) else (if f = 33548287 then ((2 : ℚ) / 1205572009983) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 1123549183 then ((1532517 : ℚ) / 110198926288617472) else (if f = 2147483647 then ((2 : ℚ) / 1205572009983) else (if f = 9418531327 then ((2 : ℚ) / 1205572009983) else (0))))))))), ((2 : ℚ) / 1205572009983), ∅⟩

private def row79 : CertRow :=
  ⟨22, 2354632831, 187072209578355573530071658587684226515959365500928, {15583,131071,1048573,33548287,164027263,1123549183,2354632831}, 2354632832, 301393002496, 61, (fun f => if f = 15583 then ((2 : ℚ) / 301393002495) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 301393002495) else (if f = 33548287 then ((2 : ℚ) / 301393002495) else (if f = 164027263 then ((2 : ℚ) / 301393002495) else (if f = 1123549183 then ((1532517 : ℚ) / 110198926288617472) else (if f = 2354632831 then ((2 : ℚ) / 301393002495) else (0)))))))), ((2 : ℚ) / 301393002495), ∅⟩

private def row80 : CertRow :=
  ⟨23, 1186586623, 22835963083295358096932575511191922182123945984, {127,2143,15583,131071,1048573,33548287,164027263,1186586623}, 4261412864, 136365211648, 61, (fun f => if f = 127 then ((58743567343046393 : ℚ) / 285770983302941856843694080) else (if f = 2143 then ((2 : ℚ) / 136365211647) else (if f = 15583 then ((2 : ℚ) / 136365211647) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 136365211647) else (if f = 33548287 then ((2 : ℚ) / 136365211647) else (if f = 164027263 then ((2 : ℚ) / 136365211647) else (if f = 1186586623 then ((1 : ℚ) / 4746346491) else (0))))))))), ((2 : ℚ) / 136365211647), {81,89,96}⟩

private def row81 : CertRow :=
  ⟨22, 2147477503, 46768052394588893382517914646921056628989841375232, {127,2143,15583,131071,33548287,164027263,1186586623,2147477503}, 17179869184, 137438953472, 61, (fun f => if f = 127 then ((5125273 : ℚ) / 123460724709130240) else (if f = 2143 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 33548287 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1186586623 then ((2 : ℚ) / 137438953471) else (if f = 2147477503 then ((2 : ℚ) / 137438953471) else (0))))))))), ((2 : ℚ) / 137438953471), {82,83,86,88}⟩

private def row82 : CertRow :=
  ⟨21, 2147483647, 100433627766186892221372630771322662657637687111424552206336, {127,2143,15583,131071,33548287,164027263,1186586623,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row83 : CertRow :=
  ⟨21, 4261412863, 1569275433846670190958947355801916604025588861116008628224, {2143,15583,131071,33548287,164027263,1186586623,2147477503,4261412863}, 68719476736, 8796093022208, 61, (fun f => if f = 2143 then ((2 : ℚ) / 8796093022207) else (if f = 15583 then ((14383093 : ℚ) / 8533600014239268864) else (if f = 131071 then ((4063231 : ℚ) / 2233767822989721600) else (if f = 33548287 then ((2 : ℚ) / 8796093022207) else (if f = 164027263 then ((44831325 : ℚ) / 7530044965242535936) else (if f = 1186586623 then ((2 : ℚ) / 8796093022207) else (if f = 2147477503 then ((2 : ℚ) / 8796093022207) else (if f = 4261412863 then ((2 : ℚ) / 8796093022207) else (0))))))))), ((2 : ℚ) / 8796093022207), {84,85}⟩

private def row84 : CertRow :=
  ⟨20, 9492692983, 12554203470773361527671578846415332832204710888928069025792, {2143,15583,131071,33548287,164027263,2147477503,4261412863,9492692983}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row85 : CertRow :=
  ⟨20, 68718952447, 822752278660603021077484591278675252491367932816789931674304512, {2143,15583,33548287,164027263,1186586623,2147477503,4261412863,68718952447}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row86 : CertRow :=
  ⟨21, 8522760703, 23945242826029513411849172299223580994042798784118784, {2143,15583,33548287,164027263,1186586623,2147477503,8522760703}, 9492692984, 303766175488, 61, (fun f => if f = 2143 then ((2 : ℚ) / 303766175487) else (if f = 15583 then ((2 : ℚ) / 303766175487) else (if f = 33548287 then ((2 : ℚ) / 303766175487) else (if f = 164027263 then ((2 : ℚ) / 303766175487) else (if f = 1186586623 then ((2 : ℚ) / 303766175487) else (if f = 2147477503 then ((2 : ℚ) / 303766175487) else (if f = 8522760703 then ((2 : ℚ) / 303766175487) else (0)))))))), ((2 : ℚ) / 303766175487), {87}⟩

private def row87 : CertRow :=
  ⟨20, 9492692983, 191561942608236107294793378393788647952342390272950272, {2143,15583,33548287,164027263,2147477503,8522760703,9492692983}, 9492692984, 19441035231232, 61, (fun f => if f = 2143 then ((2 : ℚ) / 19441035231231) else (if f = 15583 then ((2043941035399 : ℚ) / 1129271319122690774758880) else (if f = 33548287 then ((2 : ℚ) / 19441035231231) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 2147477503 then ((2 : ℚ) / 19441035231231) else (if f = 8522760703 then ((2 : ℚ) / 19441035231231) else (if f = 9492692983 then ((2 : ℚ) / 19441035231231) else (0)))))))), ((2 : ℚ) / 19441035231231), ∅⟩

private def row88 : CertRow :=
  ⟨21, 9492692983, 374144419156711147060143317175368453031918731001856, {127,2143,15583,131071,33548287,164027263,2147477503,9492692983}, 9492692984, 303766175488, 61, (fun f => if f = 127 then ((2103451 : ℚ) / 42510025837861056) else (if f = 2143 then ((2 : ℚ) / 303766175487) else (if f = 15583 then ((2 : ℚ) / 303766175487) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 33548287 then ((2 : ℚ) / 303766175487) else (if f = 164027263 then ((2 : ℚ) / 303766175487) else (if f = 2147477503 then ((2 : ℚ) / 303766175487) else (if f = 9492692983 then ((2 : ℚ) / 303766175487) else (0))))))))), ((2 : ℚ) / 303766175487), ∅⟩

private def row89 : CertRow :=
  ⟨22, 2147483647, 49039857307708443467467104868809893875799651909875269632, {127,2143,15583,131071,1048573,33548287,164027263,1186586623,2147483647}, 17179869184, 137438953472, 61, (fun f => if f = 127 then ((5125273 : ℚ) / 123460724709130240) else (if f = 2143 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 1048573 then ((2 : ℚ) / 137438953471) else (if f = 33548287 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1186586623 then ((2 : ℚ) / 137438953471) else (if f = 2147483647 then ((2 : ℚ) / 137438953471) else (0)))))))))), ((2 : ℚ) / 137438953471), {90,93,95}⟩

private def row90 : CertRow :=
  ⟨21, 4261412863, 1645504557321206042154969182557350504982735865633579863348609024, {2143,15583,131071,1048573,33548287,164027263,1186586623,2147483647,4261412863}, 68719476736, 8796093022208, 61, (fun f => if f = 2143 then ((2 : ℚ) / 8796093022207) else (if f = 15583 then ((14383093 : ℚ) / 8533600014239268864) else (if f = 131071 then ((4063231 : ℚ) / 2233767822989721600) else (if f = 1048573 then ((1 : ℚ) / 4398033928191) else (if f = 33548287 then ((2 : ℚ) / 8796093022207) else (if f = 164027263 then ((44831325 : ℚ) / 7530044965242535936) else (if f = 1186586623 then ((2 : ℚ) / 8796093022207) else (if f = 2147483647 then ((2 : ℚ) / 8796093022207) else (if f = 4261412863 then ((2 : ℚ) / 8796093022207) else (0)))))))))), ((2 : ℚ) / 8796093022207), {91,92}⟩

private def row91 : CertRow :=
  ⟨20, 9492692983, 13164036458569648337239753460458804039861886925068638906788872192, {2143,15583,131071,1048573,33548287,164027263,2147483647,4261412863,9492692983}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row92 : CertRow :=
  ⟨20, 68718952447, 862718293348820473429344482784628181556388621521298319395315527974912, {2143,15583,1048573,33548287,164027263,1186586623,2147483647,4261412863,68718952447}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row93 : CertRow :=
  ⟨21, 8522760703, 25108406941546723055343157692830665664409421777856138051584, {2143,15583,1048573,33548287,164027263,1186586623,2147483647,8522760703}, 9492692984, 303766175488, 61, (fun f => if f = 2143 then ((2 : ℚ) / 303766175487) else (if f = 15583 then ((2 : ℚ) / 303766175487) else (if f = 1048573 then ((2 : ℚ) / 303766175487) else (if f = 33548287 then ((2 : ℚ) / 303766175487) else (if f = 164027263 then ((2 : ℚ) / 303766175487) else (if f = 1186586623 then ((2 : ℚ) / 303766175487) else (if f = 2147483647 then ((2 : ℚ) / 303766175487) else (if f = 8522760703 then ((2 : ℚ) / 303766175487) else (0))))))))), ((2 : ℚ) / 303766175487), {94}⟩

private def row94 : CertRow :=
  ⟨20, 9492692983, 200867255532373784442745261542645325315275374222849104412672, {2143,15583,1048573,33548287,164027263,2147483647,8522760703,9492692983}, 17179869184, 2199023255552, 61, (fun f => if f = 2143 then ((2 : ℚ) / 2199023255551) else (if f = 15583 then ((1153457342911 : ℚ) / 1149611878553382630532320) else (if f = 1048573 then ((2 : ℚ) / 2199023255551) else (if f = 33548287 then ((2 : ℚ) / 2199023255551) else (if f = 164027263 then ((2643257 : ℚ) / 443971800179671040) else (if f = 2147483647 then ((2 : ℚ) / 2199023255551) else (if f = 8522760703 then ((2 : ℚ) / 2199023255551) else (if f = 9492692983 then ((2 : ℚ) / 2199023255551) else (0))))))))), ((2 : ℚ) / 2199023255551), ∅⟩

private def row95 : CertRow :=
  ⟨21, 9492692983, 392318858461667547739736838950479151006397215279002157056, {127,2143,15583,131071,1048573,33548287,164027263,2147483647,9492692983}, 9492692984, 303766175488, 61, (fun f => if f = 127 then ((2103451 : ℚ) / 42510025837861056) else (if f = 2143 then ((2 : ℚ) / 303766175487) else (if f = 15583 then ((2 : ℚ) / 303766175487) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 303766175487) else (if f = 33548287 then ((2 : ℚ) / 303766175487) else (if f = 164027263 then ((2 : ℚ) / 303766175487) else (if f = 2147483647 then ((2 : ℚ) / 303766175487) else (if f = 9492692983 then ((2 : ℚ) / 303766175487) else (0)))))))))), ((2 : ℚ) / 303766175487), ∅⟩

private def row96 : CertRow :=
  ⟨22, 4261412863, 766247770432944429179173513575154591809369561091801088, {2143,15583,131071,1048573,33548287,164027263,1186586623,4261412863}, 4261412864, 136365211648, 61, (fun f => if f = 2143 then ((2 : ℚ) / 136365211647) else (if f = 15583 then ((2 : ℚ) / 136365211647) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 136365211647) else (if f = 33548287 then ((2 : ℚ) / 136365211647) else (if f = 164027263 then ((2 : ℚ) / 136365211647) else (if f = 1186586623 then ((1 : ℚ) / 4746346491) else (if f = 4261412863 then ((2 : ℚ) / 136365211647) else (0))))))))), ((2 : ℚ) / 136365211647), ∅⟩

private def row97 : CertRow :=
  ⟨23, 2147477503, 5708990770823839524233143877797980545530986496, {127,2143,15583,131071,144847,33548287,164027263,2147477503}, 2147483648, 274877906944, 61, (fun f => if f = 127 then ((12162799 : ℚ) / 14443184742465536) else (if f = 2143 then ((2 : ℚ) / 274877906943) else (if f = 15583 then ((2 : ℚ) / 274877906943) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((2 : ℚ) / 274877906943) else (if f = 33548287 then ((2 : ℚ) / 274877906943) else (if f = 164027263 then ((2 : ℚ) / 274877906943) else (if f = 2147477503 then ((2 : ℚ) / 274877906943) else (0))))))))), ((2 : ℚ) / 274877906943), {98}⟩

private def row98 : CertRow :=
  ⟨22, 2147483647, 12259964326927110866866776217202473468949912977468817408, {127,2143,15583,131071,144847,33548287,164027263,2147477503,2147483647}, 2354632832, 301393002496, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((2 : ℚ) / 301393002495) else (if f = 15583 then ((2 : ℚ) / 301393002495) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 144847 then ((2 : ℚ) / 301393002495) else (if f = 33548287 then ((2 : ℚ) / 301393002495) else (if f = 164027263 then ((2 : ℚ) / 301393002495) else (if f = 2147477503 then ((2 : ℚ) / 301393002495) else (if f = 2147483647 then ((2 : ℚ) / 301393002495) else (0)))))))))), ((2 : ℚ) / 301393002495), {99}⟩

private def row99 : CertRow :=
  ⟨21, 2354632831, 1569275433846670190958947355801916604025588861116008628224, {2143,15583,131071,33548287,164027263,2147477503,2147483647,2354632831}, 2354632832, 301393002496, 61, (fun f => if f = 2143 then ((2 : ℚ) / 301393002495) else (if f = 15583 then ((2 : ℚ) / 301393002495) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 33548287 then ((2 : ℚ) / 301393002495) else (if f = 164027263 then ((2 : ℚ) / 301393002495) else (if f = 2147477503 then ((2 : ℚ) / 301393002495) else (if f = 2147483647 then ((2 : ℚ) / 301393002495) else (if f = 2354632831 then ((2 : ℚ) / 301393002495) else (0))))))))), ((2 : ℚ) / 301393002495), ∅⟩

private def row100 : CertRow :=
  ⟨23, 2147483647, 5986310706507378352962293074805895248510699696029696, {127,2143,15583,131071,144847,1048573,33548287,164027263,2147483647}, 2147483648, 274877906944, 61, (fun f => if f = 127 then ((12162799 : ℚ) / 14443184742465536) else (if f = 2143 then ((2 : ℚ) / 274877906943) else (if f = 15583 then ((2 : ℚ) / 274877906943) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((2 : ℚ) / 274877906943) else (if f = 1048573 then ((2 : ℚ) / 274877906943) else (if f = 33548287 then ((2 : ℚ) / 274877906943) else (if f = 164027263 then ((2 : ℚ) / 274877906943) else (if f = 2147483647 then ((2 : ℚ) / 274877906943) else (0)))))))))), ((2 : ℚ) / 274877906943), ∅⟩

private def row101 : CertRow :=
  ⟨24, 557385727, 44601490397061246283071436545296723011960832, {15583,131071,144847,1048573,1281463,33548287,557385727}, 1073741824, 549755813888, 31, (fun f => if f = 15583 then ((2 : ℚ) / 549755813887) else (if f = 131071 then ((262143 : ℚ) / 9007096175525888) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((288963387 : ℚ) / 310271186242109440) else (if f = 1281463 then ((2 : ℚ) / 549755813887) else (if f = 33548287 then ((2 : ℚ) / 549755813887) else (if f = 557385727 then ((1 : ℚ) / 557385726) else (0)))))))), ((2 : ℚ) / 549755813887), ∅⟩

private def row102 : CertRow :=
  ⟨24, 588658207, 696898287454081973172991196020261297061888, {2143,15583,131071,1048573,1281463,33548287,588658207}, 588658208, 18837062656, 31, (fun f => if f = 2143 then ((10613713 : ℚ) / 5962514279566336) else (if f = 15583 then ((2 : ℚ) / 18837062655) else (if f = 131071 then ((2 : ℚ) / 18837062655) else (if f = 1048573 then ((8744471 : ℚ) / 9389277369695232) else (if f = 1281463 then ((2 : ℚ) / 18837062655) else (if f = 33548287 then ((2 : ℚ) / 18837062655) else (if f = 588658207 then ((1 : ℚ) / 9418531311) else (0)))))))), ((2 : ℚ) / 18837062655), ∅⟩

private def row103 : CertRow :=
  ⟨25, 66572383, 340282366920938463463374607431768211456, {2143,15583,131071,144847,1048573,1281463,66572383}, 74161664, 9492692992, 31, (fun f => if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 9492692991) else (if f = 131071 then ((2 : ℚ) / 9492692991) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1281463 then ((1 : ℚ) / 82013631) else (if f = 66572383 then ((2 : ℚ) / 9492692991) else (0)))))))), ((2 : ℚ) / 9492692991), {104,124}⟩

private def row104 : CertRow :=
  ⟨24, 67108351, 174224571863520493293247799005065324265472, {2143,15583,144847,1048573,1281463,66572383,67108351}, 536870912, 17179869184, 31, (fun f => if f = 2143 then ((26475963 : ℚ) / 14873523285655552) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 144847 then ((24694755 : ℚ) / 14651232958283776) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1281463 then ((2 : ℚ) / 17179869183) else (if f = 66572383 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {105,106,122}⟩

private def row105 : CertRow :=
  ⟨23, 74161663, 89202980794122492566142873090593446023921664, {2143,15583,1048573,1281463,66572383,67108351,74161663}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row106 : CertRow :=
  ⟨23, 164027263, 22300745198530623141535718272648361505980416, {2143,15583,144847,1048573,66572383,67108351,164027263}, 2147483648, 17179869184, 61, (fun f => if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 144847 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 66572383 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {107,108,113,119,121}⟩

private def row107 : CertRow :=
  ⟨22, 536866807, 178405961588244985132285746181186892047843328, {2143,15583,144847,1048573,66572383,164027263,536866807}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row108 : CertRow :=
  ⟨22, 1123549183, 11692013098647223345629478661730264157247460343808, {15583,144847,1048573,66572383,67108351,164027263,1123549183}, 2147483648, 68719476736, 61, (fun f => if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 66572383 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 1123549183 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {109,110,112}⟩

private def row109 : CertRow :=
  ⟨21, 1186586623, 95780971304118053647396689196894323976171195136475136, {15583,1048573,66572383,67108351,164027263,1123549183,1186586623}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row110 : CertRow :=
  ⟨21, 2147477503, 23945242826029513411849172299223580994042798784118784, {15583,144847,66572383,67108351,164027263,1123549183,2147477503}, 4294967296, 549755813888, 61, (fun f => if f = 15583 then ((2 : ℚ) / 549755813887) else (if f = 144847 then ((2 : ℚ) / 549755813887) else (if f = 66572383 then ((2 : ℚ) / 549755813887) else (if f = 67108351 then ((2 : ℚ) / 549755813887) else (if f = 164027263 then ((2643257 : ℚ) / 443971800179671040) else (if f = 1123549183 then ((2581019 : ℚ) / 185593714477891584) else (if f = 2147477503 then ((2 : ℚ) / 549755813887) else (0)))))))), ((2 : ℚ) / 549755813887), {111}⟩

private def row111 : CertRow :=
  ⟨20, 2147483647, 51422017416287688817342786954917203280710495801049370729644032, {15583,144847,66572383,67108351,164027263,1123549183,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row112 : CertRow :=
  ⟨21, 2147483647, 25108406941546723055343157692830665664409421777856138051584, {15583,144847,1048573,66572383,67108351,164027263,1123549183,2147483647}, 4294967296, 549755813888, 61, (fun f => if f = 15583 then ((2 : ℚ) / 549755813887) else (if f = 144847 then ((2 : ℚ) / 549755813887) else (if f = 1048573 then ((2 : ℚ) / 549755813887) else (if f = 66572383 then ((2 : ℚ) / 549755813887) else (if f = 67108351 then ((2 : ℚ) / 549755813887) else (if f = 164027263 then ((2643257 : ℚ) / 443971800179671040) else (if f = 1123549183 then ((2581019 : ℚ) / 185593714477891584) else (if f = 2147483647 then ((2 : ℚ) / 549755813887) else (0))))))))), ((2 : ℚ) / 549755813887), ∅⟩

private def row113 : CertRow :=
  ⟨22, 1186586623, 182687704666362864775460604089535377456991567872, {2143,15583,1048573,66572383,67108351,164027263,1186586623}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 66572383 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 1186586623 then ((1 : ℚ) / 4746346491) else (0)))))))), ((2 : ℚ) / 68719476735), {114,117}⟩

private def row114 : CertRow :=
  ⟨21, 2147477503, 374144419156711147060143317175368453031918731001856, {2143,15583,66572383,67108351,164027263,1186586623,2147477503}, 17179869184, 137438953472, 61, (fun f => if f = 2143 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 66572383 then ((2 : ℚ) / 137438953471) else (if f = 67108351 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1186586623 then ((2 : ℚ) / 137438953471) else (if f = 2147477503 then ((2 : ℚ) / 137438953471) else (0)))))))), ((2 : ℚ) / 137438953471), {115,116}⟩

private def row115 : CertRow :=
  ⟨20, 2147483647, 803469022129495137770981046170581301261101496891396417650688, {2143,15583,66572383,67108351,164027263,1186586623,2147477503,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row116 : CertRow :=
  ⟨20, 9492692983, 2993155353253689176481146537402947624255349848014848, {2143,15583,66572383,67108351,164027263,2147477503,9492692983}, 9492692984, 4860258807808, 61, (fun f => if f = 2143 then ((2 : ℚ) / 4860258807807) else (if f = 15583 then ((2 : ℚ) / 4860258807807) else (if f = 66572383 then ((2 : ℚ) / 4860258807807) else (if f = 67108351 then ((3915253 : ℚ) / 4304833291510509568) else (if f = 164027263 then ((7991519 : ℚ) / 1342286836505182208) else (if f = 2147477503 then ((2 : ℚ) / 4860258807807) else (if f = 9492692983 then ((2 : ℚ) / 4860258807807) else (0)))))))), ((2 : ℚ) / 4860258807807), ∅⟩

private def row117 : CertRow :=
  ⟨21, 2147483647, 392318858461667547739736838950479151006397215279002157056, {2143,15583,1048573,66572383,67108351,164027263,1186586623,2147483647}, 17179869184, 137438953472, 61, (fun f => if f = 2143 then ((2 : ℚ) / 137438953471) else (if f = 15583 then ((2 : ℚ) / 137438953471) else (if f = 1048573 then ((2 : ℚ) / 137438953471) else (if f = 66572383 then ((2 : ℚ) / 137438953471) else (if f = 67108351 then ((2 : ℚ) / 137438953471) else (if f = 164027263 then ((2 : ℚ) / 137438953471) else (if f = 1186586623 then ((2 : ℚ) / 137438953471) else (if f = 2147483647 then ((2 : ℚ) / 137438953471) else (0))))))))), ((2 : ℚ) / 137438953471), {118}⟩

private def row118 : CertRow :=
  ⟨20, 9492692983, 3138550867693340381917894711603833208051177722232017256448, {2143,15583,1048573,66572383,67108351,164027263,2147483647,9492692983}, 9492692984, 4860258807808, 61, (fun f => if f = 2143 then ((2 : ℚ) / 4860258807807) else (if f = 15583 then ((2 : ℚ) / 4860258807807) else (if f = 1048573 then ((2 : ℚ) / 4860258807807) else (if f = 66572383 then ((2 : ℚ) / 4860258807807) else (if f = 67108351 then ((3915253 : ℚ) / 4304833291510509568) else (if f = 164027263 then ((7991519 : ℚ) / 1342286836505182208) else (if f = 2147483647 then ((2 : ℚ) / 4860258807807) else (if f = 9492692983 then ((2 : ℚ) / 4860258807807) else (0))))))))), ((2 : ℚ) / 4860258807807), ∅⟩

private def row119 : CertRow :=
  ⟨22, 2147477503, 45671926166590716193865151022383844364247891968, {2143,15583,144847,66572383,67108351,164027263,2147477503}, 2147483648, 17179869184, 61, (fun f => if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 144847 then ((2 : ℚ) / 17179869183) else (if f = 66572383 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {120}⟩

private def row120 : CertRow :=
  ⟨21, 2147483647, 98079714615416886934934209737619787751599303819750539264, {2143,15583,144847,66572383,67108351,164027263,2147477503,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 66572383 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row121 : CertRow :=
  ⟨22, 2147483647, 47890485652059026823698344598447161988085597568237568, {2143,15583,144847,1048573,66572383,67108351,164027263,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 2143 then ((2 : ℚ) / 68719476735) else (if f = 15583 then ((2 : ℚ) / 68719476735) else (if f = 144847 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 66572383 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row122 : CertRow :=
  ⟨23, 536866807, 1393796574908163946345982392040522594123776, {2143,15583,144847,1048573,1281463,66572383,536866807}, 1123549184, 8988393472, 31, (fun f => if f = 2143 then ((2 : ℚ) / 8988393471) else (if f = 15583 then ((2 : ℚ) / 8988393471) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1281463 then ((2 : ℚ) / 8988393471) else (if f = 66572383 then ((2 : ℚ) / 8988393471) else (if f = 536866807 then ((2 : ℚ) / 8988393471) else (0)))))))), ((2 : ℚ) / 8988393471), {123}⟩

private def row123 : CertRow :=
  ⟨22, 1123549183, 730750818665451459101842416358141509827966271488, {15583,144847,1048573,1281463,66572383,536866807,1123549183}, 1123549184, 35953573888, 31, (fun f => if f = 15583 then ((2 : ℚ) / 35953573887) else (if f = 144847 then ((47394653 : ℚ) / 28118930602065920) else (if f = 1048573 then ((16468751 : ℚ) / 17683136129269760) else (if f = 1281463 then ((2 : ℚ) / 35953573887) else (if f = 66572383 then ((2 : ℚ) / 35953573887) else (if f = 536866807 then ((2 : ℚ) / 35953573887) else (if f = 1123549183 then ((2 : ℚ) / 35953573887) else (0)))))))), ((2 : ℚ) / 35953573887), ∅⟩

private def row124 : CertRow :=
  ⟨24, 74161663, 174224571863520493293247799005065324265472, {2143,15583,131071,1048573,1281463,66572383,74161663}, 164027264, 5248872448, 31, (fun f => if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 5248872447) else (if f = 131071 then ((2 : ℚ) / 5248872447) else (if f = 1048573 then ((3570307 : ℚ) / 3833576978866176) else (if f = 1281463 then ((2 : ℚ) / 5248872447) else (if f = 66572383 then ((2 : ℚ) / 5248872447) else (if f = 74161663 then ((2 : ℚ) / 5248872447) else (0)))))))), ((2 : ℚ) / 5248872447), {125}⟩

private def row125 : CertRow :=
  ⟨23, 164027263, 22300745198530623141535718272648361505980416, {2143,15583,131071,1048573,66572383,74161663,164027263}, 2147483648, 17179869184, 61, (fun f => if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 131071 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 66572383 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {126,128,129}⟩

private def row126 : CertRow :=
  ⟨22, 1123549183, 11692013098647223345629478661730264157247460343808, {15583,131071,1048573,66572383,74161663,164027263,1123549183}, 2147477504, 68719280128, 31, (fun f => if f = 15583 then ((2 : ℚ) / 68719280127) else (if f = 131071 then ((1 : ℚ) / 34359476223) else (if f = 1048573 then ((2 : ℚ) / 68719280127) else (if f = 66572383 then ((2 : ℚ) / 68719280127) else (if f = 74161663 then ((2 : ℚ) / 68719280127) else (if f = 164027263 then ((2 : ℚ) / 68719280127) else (if f = 1123549183 then ((2 : ℚ) / 68719280127) else (0)))))))), ((2 : ℚ) / 68719280127), {127}⟩

private def row127 : CertRow :=
  ⟨21, 2147477503, 23945242826029513411849172299223580994042798784118784, {15583,131071,66572383,74161663,164027263,1123549183,2147477503}, 2147477504, 274877120512, 31, (fun f => if f = 15583 then ((2 : ℚ) / 274877120511) else (if f = 131071 then ((5242833 : ℚ) / 180140995804659712) else (if f = 66572383 then ((2 : ℚ) / 274877120511) else (if f = 74161663 then ((2 : ℚ) / 274877120511) else (if f = 164027263 then ((2 : ℚ) / 274877120511) else (if f = 1123549183 then ((1 : ℚ) / 71907147711) else (if f = 2147477503 then ((2 : ℚ) / 274877120511) else (0)))))))), ((2 : ℚ) / 274877120511), ∅⟩

private def row128 : CertRow :=
  ⟨22, 2147477503, 45671926166590716193865151022383844364247891968, {2143,15583,131071,66572383,74161663,164027263,2147477503}, 2147477504, 17179820032, 31, (fun f => if f = 2143 then ((2 : ℚ) / 17179820031) else (if f = 15583 then ((2 : ℚ) / 17179820031) else (if f = 131071 then ((2 : ℚ) / 17179820031) else (if f = 66572383 then ((2 : ℚ) / 17179820031) else (if f = 74161663 then ((2 : ℚ) / 17179820031) else (if f = 164027263 then ((2 : ℚ) / 17179820031) else (if f = 2147477503 then ((2 : ℚ) / 17179820031) else (0)))))))), ((2 : ℚ) / 17179820031), ∅⟩

private def row129 : CertRow :=
  ⟨22, 2147483647, 47890485652059026823698344598447161988085597568237568, {2143,15583,131071,1048573,66572383,74161663,164027263,2147483647}, 2147483648, 17179869184, 61, (fun f => if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 131071 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 66572383 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (if f = 2147483647 then ((2 : ℚ) / 17179869183) else (0))))))))), ((2 : ℚ) / 17179869183), ∅⟩

private def row130 : CertRow :=
  ⟨25, 67108351, 5444517870735015415413993718908291383296, {127,2143,15583,16381,144847,1048573,1281463,67108351}, 164027264, 1312218112, 31, (fun f => if f = 127 then ((460359678588035 : ℚ) / 254608782103932232323072) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 1312218111) else (if f = 16381 then ((2 : ℚ) / 1312218111) else (if f = 144847 then ((1412443 : ℚ) / 837992984068096) else (if f = 1048573 then ((2 : ℚ) / 1312218111) else (if f = 1281463 then ((2 : ℚ) / 1312218111) else (if f = 67108351 then ((2123549 : ℚ) / 570031484507136) else (0))))))))), ((2 : ℚ) / 1312218111), {131,163,165}⟩

private def row131 : CertRow :=
  ⟨24, 74161663, 2787593149816327892691964784081045188247552, {127,2143,15583,16381,1048573,1281463,67108351,74161663}, 536870912, 4294967296, 31, (fun f => if f = 127 then ((4312573 : ℚ) / 2385132778422272) else (if f = 2143 then ((3407635 : ℚ) / 1914322758402048) else (if f = 15583 then ((2 : ℚ) / 4294967295) else (if f = 16381 then ((2 : ℚ) / 4294967295) else (if f = 1048573 then ((3843527 : ℚ) / 4126943880413184) else (if f = 1281463 then ((2 : ℚ) / 4294967295) else (if f = 67108351 then ((2 : ℚ) / 4294967295) else (if f = 74161663 then ((2 : ℚ) / 4294967295) else (0))))))))), ((2 : ℚ) / 4294967295), {132,162}⟩

private def row132 : CertRow :=
  ⟨23, 164027263, 356811923176489970264571492362373784095686656, {127,2143,15583,16381,1048573,67108351,74161663,164027263}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((4228831787 : ℚ) / 12865929075379454571) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 16381 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (0))))))))), ((2 : ℚ) / 17179869183), {133,150,157,160,161}⟩

private def row133 : CertRow :=
  ⟨22, 536866807, 2854495385411919762116571938898990272765493248, {127,2143,15583,16381,1048573,74161663,164027263,536866807}, 2147483648, 274877906944, 61, (fun f => if f = 127 then ((16777087 : ℚ) / 35747047164346368) else (if f = 2143 then ((1278041304242585 : ℚ) / 3267269605065170205278208) else (if f = 15583 then ((1210046536274735 : ℚ) / 166307529597261187557359616) else (if f = 16381 then ((3843337 : ℚ) / 71258798840348672) else (if f = 1048573 then ((2 : ℚ) / 274877906943) else (if f = 74161663 then ((2 : ℚ) / 274877906943) else (if f = 164027263 then ((2 : ℚ) / 274877906943) else (if f = 536866807 then ((2 : ℚ) / 274877906943) else (0))))))))), ((2 : ℚ) / 274877906943), {134,135,139,147}⟩

private def row134 : CertRow :=
  ⟨21, 557385727, 5846006549323611672814739330865132078623730171904, {15583,16381,1048573,74161663,164027263,536866807,557385727}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row135 : CertRow :=
  ⟨21, 1123549183, 1496577676626844588240573268701473812127674924007424, {127,15583,16381,1048573,74161663,164027263,536866807,1123549183}, 4261412864, 545460846592, 61, (fun f => if f = 127 then ((6089413 : ℚ) / 101813948877111296) else (if f = 15583 then ((2 : ℚ) / 545460846591) else (if f = 16381 then ((10204941 : ℚ) / 177340775904837632) else (if f = 1048573 then ((2 : ℚ) / 545460846591) else (if f = 74161663 then ((2 : ℚ) / 545460846591) else (if f = 164027263 then ((1360631 : ℚ) / 228536912774692864) else (if f = 536866807 then ((2 : ℚ) / 545460846591) else (if f = 1123549183 then ((1 : ℚ) / 71907147711) else (0))))))))), ((2 : ℚ) / 545460846591), {136,137,138}⟩

private def row136 : CertRow :=
  ⟨20, 2147477503, 3064991081731777716716694054300618367237478244367204352, {127,15583,16381,74161663,164027263,536866807,1123549183,2147477503}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row137 : CertRow :=
  ⟨20, 2147483647, 3213876088517980551083924184682325205044405987565585670602752, {127,15583,16381,1048573,74161663,164027263,536866807,1123549183,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row138 : CertRow :=
  ⟨20, 4261412863, 50216813883093446110686315385661331328818843555712276103168, {15583,16381,1048573,74161663,164027263,536866807,1123549183,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row139 : CertRow :=
  ⟨21, 2147477503, 5846006549323611672814739330865132078623730171904, {127,2143,15583,16381,74161663,164027263,536866807,2147477503}, 4261412864, 136365211648, 61, (fun f => if f = 127 then ((7264327413695299 : ℚ) / 495300772620461291083923456) else (if f = 2143 then ((44715446476830979 : ℚ) / 130589266163603451219542016) else (if f = 15583 then ((2 : ℚ) / 136365211647) else (if f = 16381 then ((5968707 : ℚ) / 58125262369325056) else (if f = 74161663 then ((2 : ℚ) / 136365211647) else (if f = 164027263 then ((2 : ℚ) / 136365211647) else (if f = 536866807 then ((2 : ℚ) / 136365211647) else (if f = 2147477503 then ((2 : ℚ) / 136365211647) else (0))))))))), ((2 : ℚ) / 136365211647), {140,145}⟩

private def row140 : CertRow :=
  ⟨20, 2147483647, 12554203470773361527671578846415332832204710888928069025792, {127,2143,15583,16381,74161663,164027263,536866807,2147477503,2147483647}, 17179869184, 549755813888, 61, (fun f => if f = 127 then ((5732921 : ℚ) / 109349867356160000) else (if f = 2143 then ((2 : ℚ) / 549755813887) else (if f = 15583 then ((73868839735 : ℚ) / 1283049009766767803511) else (if f = 16381 then ((2 : ℚ) / 549755813887) else (if f = 74161663 then ((2 : ℚ) / 549755813887) else (if f = 164027263 then ((2643257 : ℚ) / 443971800179671040) else (if f = 536866807 then ((2 : ℚ) / 549755813887) else (if f = 2147477503 then ((2 : ℚ) / 549755813887) else (if f = 2147483647 then ((2 : ℚ) / 549755813887) else (0)))))))))), ((2 : ℚ) / 549755813887), {141,142,143,144}⟩

private def row141 : CertRow :=
  ⟨19, 4261412863, 421249166674228746791672110734681729275580381602196445017243910144, {2143,15583,16381,74161663,164027263,536866807,2147477503,2147483647,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row142 : CertRow :=
  ⟨19, 4493373823, 1606938044258990275541962092341162602522202993782792835301376, {127,15583,74161663,164027263,536866807,2147477503,2147483647,4493373823}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row143 : CertRow :=
  ⟨19, 8916538681, 25108406941546723055343157692830665664409421777856138051584, {15583,74161663,164027263,536866807,2147477503,2147483647,8916538681}, 8916538682, 285329237824, 61, (fun f => if f = 15583 then ((2 : ℚ) / 285329237823) else (if f = 74161663 then ((2 : ℚ) / 285329237823) else (if f = 164027263 then ((2 : ℚ) / 285329237823) else (if f = 536866807 then ((2 : ℚ) / 285329237823) else (if f = 2147477503 then ((2 : ℚ) / 285329237823) else (if f = 2147483647 then ((2 : ℚ) / 285329237823) else (if f = 8916538681 then ((2 : ℚ) / 285329237823) else (0)))))))), ((2 : ℚ) / 285329237823), ∅⟩

private def row144 : CertRow :=
  ⟨19, 17042530303, 102844034832575377634685573909834406561420991602098741459288064, {2143,15583,74161663,164027263,536866807,2147477503,2147483647,17042530303}, 17042530304, 545360969728, 61, (fun f => if f = 2143 then ((2 : ℚ) / 545360969727) else (if f = 15583 then ((2 : ℚ) / 545360969727) else (if f = 74161663 then ((2 : ℚ) / 545360969727) else (if f = 164027263 then ((1 : ℚ) / 167963917311) else (if f = 536866807 then ((2 : ℚ) / 545360969727) else (if f = 2147477503 then ((2 : ℚ) / 545360969727) else (if f = 2147483647 then ((2 : ℚ) / 545360969727) else (if f = 17042530303 then ((2 : ℚ) / 545360969727) else (0))))))))), ((2 : ℚ) / 545360969727), ∅⟩

private def row145 : CertRow :=
  ⟨20, 4261412863, 196159429230833773869868419475239575503198607639501078528, {2143,15583,16381,74161663,164027263,536866807,2147477503,4261412863}, 4493373824, 143787962368, 61, (fun f => if f = 2143 then ((2 : ℚ) / 143787962367) else (if f = 15583 then ((414621 : ℚ) / 8765493920906240) else (if f = 16381 then ((2 : ℚ) / 143787962367) else (if f = 74161663 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 536866807 then ((2 : ℚ) / 143787962367) else (if f = 2147477503 then ((2 : ℚ) / 143787962367) else (if f = 4261412863 then ((2 : ℚ) / 143787962367) else (0))))))))), ((2 : ℚ) / 143787962367), {146}⟩

private def row146 : CertRow :=
  ⟨19, 4493373823, 25108406941546723055343157692830665664409421777856138051584, {15583,74161663,164027263,536866807,2147477503,4261412863,4493373823}, 4493373824, 143787962368, 61, (fun f => if f = 15583 then ((2 : ℚ) / 143787962367) else (if f = 74161663 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 536866807 then ((2 : ℚ) / 143787962367) else (if f = 2147477503 then ((2 : ℚ) / 143787962367) else (if f = 4261412863 then ((2 : ℚ) / 143787962367) else (if f = 4493373823 then ((2 : ℚ) / 143787962367) else (0)))))))), ((2 : ℚ) / 143787962367), ∅⟩

private def row147 : CertRow :=
  ⟨21, 2147483647, 6129982163463555433433388108601236734474956488734408704, {127,2143,15583,16381,1048573,74161663,164027263,536866807,2147483647}, 4261412864, 136365211648, 61, (fun f => if f = 127 then ((7264327413695299 : ℚ) / 495300772620461291083923456) else (if f = 2143 then ((44715446476830979 : ℚ) / 130589266163603451219542016) else (if f = 15583 then ((2 : ℚ) / 136365211647) else (if f = 16381 then ((5968707 : ℚ) / 58125262369325056) else (if f = 1048573 then ((2 : ℚ) / 136365211647) else (if f = 74161663 then ((2 : ℚ) / 136365211647) else (if f = 164027263 then ((2 : ℚ) / 136365211647) else (if f = 536866807 then ((2 : ℚ) / 136365211647) else (if f = 2147483647 then ((2 : ℚ) / 136365211647) else (0)))))))))), ((2 : ℚ) / 136365211647), {148}⟩

private def row148 : CertRow :=
  ⟨20, 4261412863, 205688069665150755269371147819668813122841983204197482918576128, {2143,15583,16381,1048573,74161663,164027263,536866807,2147483647,4261412863}, 4493373824, 143787962368, 61, (fun f => if f = 2143 then ((2 : ℚ) / 143787962367) else (if f = 15583 then ((414621 : ℚ) / 8765493920906240) else (if f = 16381 then ((2 : ℚ) / 143787962367) else (if f = 1048573 then ((2 : ℚ) / 143787962367) else (if f = 74161663 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 536866807 then ((2 : ℚ) / 143787962367) else (if f = 2147483647 then ((2 : ℚ) / 143787962367) else (if f = 4261412863 then ((2 : ℚ) / 143787962367) else (0)))))))))), ((2 : ℚ) / 143787962367), {149}⟩

private def row149 : CertRow :=
  ⟨19, 4493373823, 26328072917139296674479506920917608079723773850137277813577744384, {15583,1048573,74161663,164027263,536866807,2147483647,4261412863,4493373823}, 4493373824, 143787962368, 61, (fun f => if f = 15583 then ((2 : ℚ) / 143787962367) else (if f = 1048573 then ((2 : ℚ) / 143787962367) else (if f = 74161663 then ((2 : ℚ) / 143787962367) else (if f = 164027263 then ((2 : ℚ) / 143787962367) else (if f = 536866807 then ((2 : ℚ) / 143787962367) else (if f = 2147483647 then ((2 : ℚ) / 143787962367) else (if f = 4261412863 then ((2 : ℚ) / 143787962367) else (if f = 4493373823 then ((2 : ℚ) / 143787962367) else (0))))))))), ((2 : ℚ) / 143787962367), ∅⟩

private def row150 : CertRow :=
  ⟨22, 557385727, 730750818665451459101842416358141509827966271488, {15583,16381,1048573,67108351,74161663,164027263,557385727}, 2147483648, 17179869184, 61, (fun f => if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 16381 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (if f = 557385727 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {151,154,156}⟩

private def row151 : CertRow :=
  ⟨21, 1114771453, 1461501637330902918203684832716283019655932542976, {15583,16381,1048573,67108351,74161663,164027263,1114771453}, 2147483648, 68719476736, 61, (fun f => if f = 15583 then ((1716454333 : ℚ) / 53460375406267951485) else (if f = 16381 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 1114771453 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {152,153}⟩

private def row152 : CertRow :=
  ⟨20, 2147477503, 2993155353253689176481146537402947624255349848014848, {15583,16381,67108351,74161663,164027263,1114771453,2147477503}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row153 : CertRow :=
  ⟨20, 2147483647, 3138550867693340381917894711603833208051177722232017256448, {15583,16381,1048573,67108351,74161663,164027263,1114771453,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row154 : CertRow :=
  ⟨21, 2147477503, 1496577676626844588240573268701473812127674924007424, {15583,16381,67108351,74161663,164027263,557385727,2147477503}, 2147483648, 68719476736, 61, (fun f => if f = 15583 then ((1716454333 : ℚ) / 53460375406267951485) else (if f = 16381 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 557385727 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {155}⟩

private def row155 : CertRow :=
  ⟨20, 2147483647, 3213876088517980551083924184682325205044405987565585670602752, {15583,16381,67108351,74161663,164027263,557385727,2147477503,2147483647}, 2147483648, 274877906944, 61, (fun f => if f = 15583 then ((80734657067 : ℚ) / 1496890511391839609451) else (if f = 16381 then ((2 : ℚ) / 274877906943) else (if f = 67108351 then ((2 : ℚ) / 274877906943) else (if f = 74161663 then ((2 : ℚ) / 274877906943) else (if f = 164027263 then ((2 : ℚ) / 274877906943) else (if f = 557385727 then ((2 : ℚ) / 274877906943) else (if f = 2147477503 then ((2 : ℚ) / 274877906943) else (if f = 2147483647 then ((2 : ℚ) / 274877906943) else (0))))))))), ((2 : ℚ) / 274877906943), ∅⟩

private def row156 : CertRow :=
  ⟨21, 2147483647, 1569275433846670190958947355801916604025588861116008628224, {15583,16381,1048573,67108351,74161663,164027263,557385727,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 15583 then ((1716454333 : ℚ) / 53460375406267951485) else (if f = 16381 then ((2 : ℚ) / 68719476735) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 557385727 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row157 : CertRow :=
  ⟨22, 1123549183, 187072209578355573530071658587684226515959365500928, {127,15583,16381,1048573,67108351,74161663,164027263,1123549183}, 2147477504, 68719280128, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 15583 then ((266437 : ℚ) / 8298420009517056) else (if f = 16381 then ((2 : ℚ) / 68719280127) else (if f = 1048573 then ((2 : ℚ) / 68719280127) else (if f = 67108351 then ((2 : ℚ) / 68719280127) else (if f = 74161663 then ((2 : ℚ) / 68719280127) else (if f = 164027263 then ((2 : ℚ) / 68719280127) else (if f = 1123549183 then ((2 : ℚ) / 68719280127) else (0))))))))), ((2 : ℚ) / 68719280127), {158}⟩

private def row158 : CertRow :=
  ⟨21, 2147477503, 383123885216472214589586756787577295904684780545900544, {127,15583,16381,67108351,74161663,164027263,1123549183,2147477503}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 16381 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (if f = 1123549183 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (0))))))))), ((2 : ℚ) / 17179869183), {159}⟩

private def row159 : CertRow :=
  ⟨20, 2147483647, 822752278660603021077484591278675252491367932816789931674304512, {127,15583,16381,67108351,74161663,164027263,1123549183,2147477503,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 127 then ((16777087 : ℚ) / 35747047164346368) else (if f = 15583 then ((1716454333 : ℚ) / 53460375406267951485) else (if f = 16381 then ((2 : ℚ) / 68719476735) else (if f = 67108351 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 164027263 then ((2 : ℚ) / 68719476735) else (if f = 1123549183 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0)))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row160 : CertRow :=
  ⟨22, 2147477503, 730750818665451459101842416358141509827966271488, {127,2143,15583,16381,67108351,74161663,164027263,2147477503}, 2147477504, 68719280128, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((4499215 : ℚ) / 10894170557612032) else (if f = 15583 then ((2 : ℚ) / 68719280127) else (if f = 16381 then ((266437 : ℚ) / 8298420009517056) else (if f = 67108351 then ((2 : ℚ) / 68719280127) else (if f = 74161663 then ((2 : ℚ) / 68719280127) else (if f = 164027263 then ((2 : ℚ) / 68719280127) else (if f = 2147477503 then ((2 : ℚ) / 68719280127) else (0))))))))), ((2 : ℚ) / 68719280127), ∅⟩

private def row161 : CertRow :=
  ⟨22, 2147483647, 766247770432944429179173513575154591809369561091801088, {127,2143,15583,16381,1048573,67108351,74161663,164027263,2147483647}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((4228831787 : ℚ) / 12865929075379454571) else (if f = 15583 then ((2 : ℚ) / 17179869183) else (if f = 16381 then ((2 : ℚ) / 17179869183) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 67108351 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 164027263 then ((2 : ℚ) / 17179869183) else (if f = 2147483647 then ((2 : ℚ) / 17179869183) else (0)))))))))), ((2 : ℚ) / 17179869183), ∅⟩

private def row162 : CertRow :=
  ⟨23, 536866807, 22300745198530623141535718272648361505980416, {127,2143,15583,16381,1048573,1281463,74161663,536866807}, 536866808, 17179737856, 31, (fun f => if f = 127 then ((7350139 : ℚ) / 4065103930962432) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 17179737855) else (if f = 16381 then ((2 : ℚ) / 17179737855) else (if f = 1048573 then ((209101 : ℚ) / 224519846572832) else (if f = 1281463 then ((2 : ℚ) / 17179737855) else (if f = 74161663 then ((2 : ℚ) / 17179737855) else (if f = 536866807 then ((2 : ℚ) / 17179737855) else (0))))))))), ((2 : ℚ) / 17179737855), ∅⟩

private def row163 : CertRow :=
  ⟨24, 147164551, 43556142965880123323311949751266331066368, {2143,15583,16381,1048573,1281463,67108351,147164551}, 164027264, 1312218112, 31, (fun f => if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 1312218111) else (if f = 16381 then ((2 : ℚ) / 1312218111) else (if f = 1048573 then ((2 : ℚ) / 1312218111) else (if f = 1281463 then ((2 : ℚ) / 1312218111) else (if f = 67108351 then ((2123549 : ℚ) / 570031484507136) else (if f = 147164551 then ((2 : ℚ) / 1312218111) else (0)))))))), ((2 : ℚ) / 1312218111), {164}⟩

private def row164 : CertRow :=
  ⟨23, 164027263, 5575186299632655785383929568162090376495104, {2143,15583,16381,1048573,67108351,147164551,164027263}, 164027264, 20995489792, 31, (fun f => if f = 2143 then ((34717265 : ℚ) / 19503277346013184) else (if f = 15583 then ((2 : ℚ) / 20995489791) else (if f = 16381 then ((2 : ℚ) / 20995489791) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 67108351 then ((39081127 : ℚ) / 10490679913684992) else (if f = 147164551 then ((2 : ℚ) / 20995489791) else (if f = 164027263 then ((2 : ℚ) / 20995489791) else (0)))))))), ((2 : ℚ) / 20995489791), ∅⟩

private def row165 : CertRow :=
  ⟨24, 164027263, 696898287454081973172991196020261297061888, {127,2143,15583,16381,144847,1048573,67108351,164027263}, 164027264, 5248872448, 31, (fun f => if f = 127 then ((460359678588035 : ℚ) / 254608782103932232323072) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 5248872447) else (if f = 16381 then ((2 : ℚ) / 5248872447) else (if f = 144847 then ((1 : ℚ) / 593293311) else (if f = 1048573 then ((3570307 : ℚ) / 3833576978866176) else (if f = 67108351 then ((15858441 : ℚ) / 4256935283904512) else (if f = 164027263 then ((2 : ℚ) / 5248872447) else (0))))))))), ((2 : ℚ) / 5248872447), ∅⟩

private def row166 : CertRow :=
  ⟨25, 74161663, 5444517870735015415413993718908291383296, {127,2143,15583,16381,131071,1048573,1281463,74161663}, 74161664, 2373173248, 31, (fun f => if f = 127 then ((190161566192651 : ℚ) / 105171688623537477009408) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 15583 then ((2 : ℚ) / 2373173247) else (if f = 16381 then ((2 : ℚ) / 2373173247) else (if f = 131071 then ((2 : ℚ) / 2373173247) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1281463 then ((26283705 : ℚ) / 2155622083182592) else (if f = 74161663 then ((2 : ℚ) / 2373173247) else (0))))))))), ((2 : ℚ) / 2373173247), ∅⟩

private def row167 : CertRow :=
  ⟨26, 1994623, 170141183460469231731687303715884105728, {127,2143,16381,131071,144847,160183,1048573,1994623}, 4194272, 134216704, 31, (fun f => if f = 127 then ((132095 : ℚ) / 4363619926272) else (if f = 2143 then ((2 : ℚ) / 134216703) else (if f = 16381 then ((1 : ℚ) / 16774143) else (if f = 131071 then ((1 : ℚ) / 33554175) else (if f = 144847 then ((1 : ℚ) / 37080831) else (if f = 160183 then ((2 : ℚ) / 134216703) else (if f = 1048573 then ((2 : ℚ) / 134216703) else (if f = 1994623 then ((2 : ℚ) / 134216703) else (0))))))))), ((2 : ℚ) / 134216703), {168}⟩

private def row168 : CertRow :=
  ⟨25, 4194271, 5444517870735015415413993718908291383296, {127,2143,16381,144847,160183,1048573,1994623,4194271}, 33554432, 4294967296, 31, (fun f => if f = 127 then ((469821657 : ℚ) / 15884789080013705) else (if f = 2143 then ((3407635 : ℚ) / 1914322758402048) else (if f = 16381 then ((2 : ℚ) / 4294967295) else (if f = 144847 then ((39288051 : ℚ) / 1456833579450368) else (if f = 160183 then ((2 : ℚ) / 4294967295) else (if f = 1048573 then ((3843527 : ℚ) / 4126943880413184) else (if f = 1994623 then ((33541193 : ℚ) / 4281730206793728) else (if f = 4194271 then ((2 : ℚ) / 4294967295) else (0))))))))), ((2 : ℚ) / 4294967295), {169,230}⟩

private def row169 : CertRow :=
  ⟨24, 33548287, 11150372599265311570767859136324180752990208, {127,2143,144847,160183,1048573,1994623,4194271,33548287}, 33554168, 4294933504, 31, (fun f => if f = 127 then ((2758771 : ℚ) / 1525779422229504) else (if f = 2143 then ((3787201 : ℚ) / 2127553292808704) else (if f = 144847 then ((1 : ℚ) / 37080831) else (if f = 160183 then ((2 : ℚ) / 4294933503) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1994623 then ((1 : ℚ) / 127655871) else (if f = 4194271 then ((2 : ℚ) / 4294933503) else (if f = 33548287 then ((2 : ℚ) / 4294933503) else (0))))))))), ((2 : ℚ) / 4294933503), {170}⟩

private def row170 : CertRow :=
  ⟨23, 33554167, 89202980794122492566142873090593446023921664, {127,2143,144847,160183,1048573,1994623,33548287,33554167}, 268435456, 2147483648, 31, (fun f => if f = 127 then ((107182133799227 : ℚ) / 59278676693902673575936) else (if f = 2143 then ((3407635 : ℚ) / 1914322758402048) else (if f = 144847 then ((110581 : ℚ) / 65606967623680) else (if f = 160183 then ((2 : ℚ) / 2147483647) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1994623 then ((2 : ℚ) / 2147483647) else (if f = 33548287 then ((2 : ℚ) / 2147483647) else (if f = 33554167 then ((1 : ℚ) / 536866671) else (0))))))))), ((2 : ℚ) / 2147483647), {171,227,229}⟩

private def row171 : CertRow :=
  ⟨22, 74161663, 45671926166590716193865151022383844364247891968, {127,2143,160183,1048573,1994623,33548287,33554167,74161663}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 33554167 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (0))))))))), ((2 : ℚ) / 17179869183), {172,203,220,224,225,226}⟩

private def row172 : CertRow :=
  ⟨21, 255311743, 5846006549323611672814739330865132078623730171904, {127,2143,160183,1048573,33548287,33554167,74161663,255311743}, 2147483648, 274877906944, 61, (fun f => if f = 127 then ((16777087 : ℚ) / 35747047164346368) else (if f = 2143 then ((2 : ℚ) / 274877906943) else (if f = 160183 then ((59129519 : ℚ) / 155181772609421312) else (if f = 1048573 then ((2 : ℚ) / 274877906943) else (if f = 33548287 then ((2 : ℚ) / 274877906943) else (if f = 33554167 then ((2 : ℚ) / 274877906943) else (if f = 74161663 then ((2 : ℚ) / 274877906943) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (0))))))))), ((2 : ℚ) / 274877906943), {173,174,181,190,199}⟩

private def row173 : CertRow :=
  ⟨20, 557385727, 11972621413014756705924586149611790497021399392059392, {160183,1048573,33548287,33554167,74161663,255311743,557385727}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row174 : CertRow :=
  ⟨20, 1073733343, 187072209578355573530071658587684226515959365500928, {127,2143,160183,1048573,33548287,74161663,255311743,1073733343}, 34359738368, 274877906944, 61, (fun f => if f = 127 then ((26578357817 : ℚ) / 544757412494045777465) else (if f = 2143 then ((2 : ℚ) / 274877906943) else (if f = 160183 then ((2 : ℚ) / 274877906943) else (if f = 1048573 then ((2 : ℚ) / 274877906943) else (if f = 33548287 then ((2 : ℚ) / 274877906943) else (if f = 74161663 then ((2 : ℚ) / 274877906943) else (if f = 255311743 then ((2 : ℚ) / 274877906943) else (if f = 1073733343 then ((2 : ℚ) / 274877906943) else (0))))))))), ((2 : ℚ) / 274877906943), {175,176,177,178,179,180}⟩

private def row175 : CertRow :=
  ⟨19, 1123549183, 98079714615416886934934209737619787751599303819750539264, {127,160183,1048573,33548287,74161663,255311743,1073733343,1123549183}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row176 : CertRow :=
  ⟨19, 2147477503, 383123885216472214589586756787577295904684780545900544, {127,2143,160183,33548287,74161663,255311743,1073733343,2147477503}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row177 : CertRow :=
  ⟨19, 2147483647, 401734511064747568885490523085290650630550748445698208825344, {127,2143,160183,1048573,33548287,74161663,255311743,1073733343,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row178 : CertRow :=
  ⟨19, 4261412863, 6277101735386680763835789423207666416102355444464034512896, {2143,160183,1048573,33548287,74161663,255311743,1073733343,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row179 : CertRow :=
  ⟨19, 5248876543, 6129982163463555433433388108601236734474956488734408704, {127,2143,1048573,33548287,74161663,255311743,1073733343,5248876543}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row180 : CertRow :=
  ⟨19, 32679903103, 23945242826029513411849172299223580994042798784118784, {127,2143,160183,1048573,33548287,74161663,1073733343,32679903103}, 32679903104, 1045756899328, 61, (fun f => if f = 127 then ((112231579193 : ℚ) / 2072497673279014051385) else (if f = 2143 then ((2 : ℚ) / 1045756899327) else (if f = 160183 then ((4038903 : ℚ) / 999436143229165568) else (if f = 1048573 then ((2 : ℚ) / 1045756899327) else (if f = 33548287 then ((2 : ℚ) / 1045756899327) else (if f = 74161663 then ((2 : ℚ) / 1045756899327) else (if f = 1073733343 then ((2 : ℚ) / 1045756899327) else (if f = 32679903103 then ((2 : ℚ) / 1045756899327) else (0))))))))), ((2 : ℚ) / 1045756899327), ∅⟩

private def row181 : CertRow :=
  ⟨20, 1123549183, 3064991081731777716716694054300618367237478244367204352, {127,160183,1048573,33548287,33554167,74161663,255311743,1123549183}, 8589934592, 274877906944, 61, (fun f => if f = 127 then ((2 : ℚ) / 274877906943) else (if f = 160183 then ((2 : ℚ) / 274877906943) else (if f = 1048573 then ((2 : ℚ) / 274877906943) else (if f = 33548287 then ((2 : ℚ) / 274877906943) else (if f = 33554167 then ((2 : ℚ) / 274877906943) else (if f = 74161663 then ((2 : ℚ) / 274877906943) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 1123549183 then ((2581019 : ℚ) / 185593714477891584) else (0))))))))), ((2 : ℚ) / 274877906943), {182,183,184,185,186}⟩

private def row182 : CertRow :=
  ⟨19, 2147477503, 6277101735386680763835789423207666416102355444464034512896, {127,160183,33548287,33554167,74161663,255311743,1123549183,2147477503}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row183 : CertRow :=
  ⟨19, 2147483647, 6582018229284824168619876730229402019930943462534319453394436096, {127,160183,1048573,33548287,33554167,74161663,255311743,1123549183,2147483647}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row184 : CertRow :=
  ⟨19, 4261412863, 102844034832575377634685573909834406561420991602098741459288064, {160183,1048573,33548287,33554167,74161663,255311743,1123549183,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row185 : CertRow :=
  ⟨19, 5248876543, 100433627766186892221372630771322662657637687111424552206336, {127,1048573,33548287,33554167,74161663,255311743,1123549183,5248876543}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row186 : CertRow :=
  ⟨19, 8522758417, 6129982163463555433433388108601236734474956488734408704, {160183,1048573,33548287,74161663,255311743,1123549183,8522758417}, 32679903104, 4183027597312, 61, (fun f => if f = 160183 then ((18234035 : ℚ) / 3330083172054499328) else (if f = 1048573 then ((2 : ℚ) / 4183027597311) else (if f = 33548287 then ((2 : ℚ) / 4183027597311) else (if f = 74161663 then ((2 : ℚ) / 4183027597311) else (if f = 255311743 then ((2 : ℚ) / 4183027597311) else (if f = 1123549183 then ((1 : ℚ) / 71907147711) else (if f = 8522758417 then ((2 : ℚ) / 4183027597311) else (0)))))))), ((2 : ℚ) / 4183027597311), {187}⟩

private def row187 : CertRow :=
  ⟨18, 32679903103, 784637716923335095479473677900958302012794430558004314112, {160183,1048573,33548287,74161663,1123549183,8522758417,32679903103}, 549755813888, 17592186044416, 61, (fun f => if f = 160183 then ((2 : ℚ) / 17592186044415) else (if f = 1048573 then ((1 : ℚ) / 4398033928191) else (if f = 33548287 then ((2 : ℚ) / 17592186044415) else (if f = 74161663 then ((2 : ℚ) / 17592186044415) else (if f = 1123549183 then ((2 : ℚ) / 17592186044415) else (if f = 8522758417 then ((2 : ℚ) / 17592186044415) else (if f = 32679903103 then ((1 : ℚ) / 2091513798591) else (0)))))))), ((2 : ℚ) / 17592186044415), {188,189}⟩

private def row188 : CertRow :=
  ⟨17, 143814295423, 100433627766186892221372630771322662657637687111424552206336, {160183,1048573,33548287,74161663,8522758417,32679903103,143814295423}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row189 : CertRow :=
  ⟨17, 335927137717, 1569275433846670190958947355801916604025588861116008628224, {33548287,74161663,1123549183,8522758417,32679903103,335927137717}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row190 : CertRow :=
  ⟨20, 2147477503, 11972621413014756705924586149611790497021399392059392, {127,2143,160183,33548287,33554167,74161663,255311743,2147477503}, 5248876544, 41991012352, 61, (fun f => if f = 127 then ((11156084645 : ℚ) / 59646542318474199336) else (if f = 2143 then ((2 : ℚ) / 41991012351) else (if f = 160183 then ((2 : ℚ) / 41991012351) else (if f = 33548287 then ((2 : ℚ) / 41991012351) else (if f = 33554167 then ((2 : ℚ) / 41991012351) else (if f = 74161663 then ((2 : ℚ) / 41991012351) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 2147477503 then ((2 : ℚ) / 41991012351) else (0))))))))), ((2 : ℚ) / 41991012351), {191,196,198}⟩

private def row191 : CertRow :=
  ⟨19, 2147483647, 25711008708143844408671393477458601640355247900524685364822016, {127,2143,160183,33548287,33554167,74161663,255311743,2147477503,2147483647}, 34359738368, 1099511627776, 61, (fun f => if f = 127 then ((23727309 : ℚ) / 437399469424640000) else (if f = 2143 then ((2 : ℚ) / 1099511627775) else (if f = 160183 then ((2 : ℚ) / 1099511627775) else (if f = 33548287 then ((2 : ℚ) / 1099511627775) else (if f = 33554167 then ((2 : ℚ) / 1099511627775) else (if f = 74161663 then ((2 : ℚ) / 1099511627775) else (if f = 255311743 then ((2 : ℚ) / 1099511627775) else (if f = 2147477503 then ((2 : ℚ) / 1099511627775) else (if f = 2147483647 then ((2 : ℚ) / 1099511627775) else (0)))))))))), ((2 : ℚ) / 1099511627775), {192,193,194,195}⟩

private def row192 : CertRow :=
  ⟨18, 4261412863, 862718293348820473429344482784628181556388621521298319395315527974912, {2143,160183,33548287,33554167,74161663,255311743,2147477503,2147483647,4261412863}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row193 : CertRow :=
  ⟨18, 5248876543, 842498333348457493583344221469363458551160763204392890034487820288, {127,2143,33548287,33554167,74161663,255311743,2147477503,2147483647,5248876543}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row194 : CertRow :=
  ⟨18, 8522758417, 51422017416287688817342786954917203280710495801049370729644032, {2143,160183,33548287,74161663,255311743,2147477503,2147483647,8522758417}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row195 : CertRow :=
  ⟨18, 32679903103, 3291009114642412084309938365114701009965471731267159726697218048, {127,2143,160183,33548287,33554167,74161663,2147477503,2147483647,32679903103}, 32679903104, 1045756899328, 61, (fun f => if f = 127 then ((112231579193 : ℚ) / 2072497673279014051385) else (if f = 2143 then ((2 : ℚ) / 1045756899327) else (if f = 160183 then ((2 : ℚ) / 1045756899327) else (if f = 33548287 then ((2 : ℚ) / 1045756899327) else (if f = 33554167 then ((2 : ℚ) / 1045756899327) else (if f = 74161663 then ((2 : ℚ) / 1045756899327) else (if f = 2147477503 then ((2 : ℚ) / 1045756899327) else (if f = 2147483647 then ((2 : ℚ) / 1045756899327) else (if f = 32679903103 then ((2 : ℚ) / 1045756899327) else (0)))))))))), ((2 : ℚ) / 1045756899327), ∅⟩

private def row196 : CertRow :=
  ⟨19, 4261412863, 401734511064747568885490523085290650630550748445698208825344, {2143,160183,33548287,33554167,74161663,255311743,2147477503,4261412863}, 5248876544, 167964049408, 61, (fun f => if f = 2143 then ((2 : ℚ) / 167964049407) else (if f = 160183 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 33554167 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 255311743 then ((8496169 : ℚ) / 138826989829095424) else (if f = 2147477503 then ((2 : ℚ) / 167964049407) else (if f = 4261412863 then ((2 : ℚ) / 167964049407) else (0))))))))), ((2 : ℚ) / 167964049407), {197}⟩

private def row197 : CertRow :=
  ⟨18, 5248876543, 13164036458569648337239753460458804039861886925068638906788872192, {2143,33548287,33554167,74161663,255311743,2147477503,4261412863,5248876543}, 5248876544, 671856197632, 61, (fun f => if f = 2143 then ((2 : ℚ) / 671856197631) else (if f = 33548287 then ((2 : ℚ) / 671856197631) else (if f = 33554167 then ((2 : ℚ) / 671856197631) else (if f = 74161663 then ((2 : ℚ) / 671856197631) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 2147477503 then ((2 : ℚ) / 671856197631) else (if f = 4261412863 then ((2 : ℚ) / 671856197631) else (if f = 5248876543 then ((1 : ℚ) / 335928098751) else (0))))))))), ((2 : ℚ) / 671856197631), ∅⟩

private def row198 : CertRow :=
  ⟨19, 5248876543, 392318858461667547739736838950479151006397215279002157056, {127,2143,33548287,33554167,74161663,255311743,2147477503,5248876543}, 5248876544, 671856197632, 61, (fun f => if f = 127 then ((221111146405 : ℚ) / 954344677116894085416) else (if f = 2143 then ((2 : ℚ) / 671856197631) else (if f = 33548287 then ((2 : ℚ) / 671856197631) else (if f = 33554167 then ((2 : ℚ) / 671856197631) else (if f = 74161663 then ((2 : ℚ) / 671856197631) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 2147477503 then ((2 : ℚ) / 671856197631) else (if f = 5248876543 then ((1 : ℚ) / 335928098751) else (0))))))))), ((2 : ℚ) / 671856197631), ∅⟩

private def row199 : CertRow :=
  ⟨20, 2147483647, 12554203470773361527671578846415332832204710888928069025792, {127,2143,160183,1048573,33548287,33554167,74161663,255311743,2147483647}, 5248876544, 167964049408, 61, (fun f => if f = 127 then ((32792071 : ℚ) / 147209067750752256) else (if f = 2143 then ((2 : ℚ) / 167964049407) else (if f = 160183 then ((2 : ℚ) / 167964049407) else (if f = 1048573 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 33554167 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 255311743 then ((8496169 : ℚ) / 138826989829095424) else (if f = 2147483647 then ((2 : ℚ) / 167964049407) else (0)))))))))), ((2 : ℚ) / 167964049407), {200,202}⟩

private def row200 : CertRow :=
  ⟨19, 4261412863, 421249166674228746791672110734681729275580381602196445017243910144, {2143,160183,1048573,33548287,33554167,74161663,255311743,2147483647,4261412863}, 5248876544, 167964049408, 61, (fun f => if f = 2143 then ((2 : ℚ) / 167964049407) else (if f = 160183 then ((2 : ℚ) / 167964049407) else (if f = 1048573 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 33554167 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 255311743 then ((8496169 : ℚ) / 138826989829095424) else (if f = 2147483647 then ((2 : ℚ) / 167964049407) else (if f = 4261412863 then ((2 : ℚ) / 167964049407) else (0)))))))))), ((2 : ℚ) / 167964049407), {201}⟩

private def row201 : CertRow :=
  ⟨18, 5248876543, 13803492693581127574869511724554050904902217944340773110325048447598592, {2143,1048573,33548287,33554167,74161663,255311743,2147483647,4261412863,5248876543}, 5248876544, 671856197632, 61, (fun f => if f = 2143 then ((2 : ℚ) / 671856197631) else (if f = 1048573 then ((2 : ℚ) / 671856197631) else (if f = 33548287 then ((2 : ℚ) / 671856197631) else (if f = 33554167 then ((2 : ℚ) / 671856197631) else (if f = 74161663 then ((2 : ℚ) / 671856197631) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 2147483647 then ((2 : ℚ) / 671856197631) else (if f = 4261412863 then ((2 : ℚ) / 671856197631) else (if f = 5248876543 then ((1 : ℚ) / 335928098751) else (0)))))))))), ((2 : ℚ) / 671856197631), ∅⟩

private def row202 : CertRow :=
  ⟨19, 5248876543, 411376139330301510538742295639337626245683966408394965837152256, {127,2143,1048573,33548287,33554167,74161663,255311743,2147483647,5248876543}, 5248876544, 671856197632, 61, (fun f => if f = 127 then ((221111146405 : ℚ) / 954344677116894085416) else (if f = 2143 then ((2 : ℚ) / 671856197631) else (if f = 1048573 then ((2 : ℚ) / 671856197631) else (if f = 33548287 then ((2 : ℚ) / 671856197631) else (if f = 33554167 then ((2 : ℚ) / 671856197631) else (if f = 74161663 then ((2 : ℚ) / 671856197631) else (if f = 255311743 then ((1 : ℚ) / 16339951551) else (if f = 2147483647 then ((2 : ℚ) / 671856197631) else (if f = 5248876543 then ((1 : ℚ) / 335928098751) else (0)))))))))), ((2 : ℚ) / 671856197631), ∅⟩

private def row203 : CertRow :=
  ⟨21, 557385727, 93536104789177786765035829293842113257979682750464, {160183,1048573,1994623,33548287,33554167,74161663,557385727}, 2147477504, 17179820032, 31, (fun f => if f = 160183 then ((646633 : ℚ) / 1697048392491008) else (if f = 1048573 then ((2 : ℚ) / 17179820031) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179820031) else (if f = 33554167 then ((2 : ℚ) / 17179820031) else (if f = 74161663 then ((2 : ℚ) / 17179820031) else (if f = 557385727 then ((2 : ℚ) / 17179820031) else (0)))))))), ((2 : ℚ) / 17179820031), {204,216,219}⟩

private def row204 : CertRow :=
  ⟨20, 1073733343, 2993155353253689176481146537402947624255349848014848, {160183,1048573,1994623,33548287,74161663,557385727,1073733343}, 2147477504, 274877120512, 31, (fun f => if f = 160183 then ((49822375 : ℚ) / 130755747702112256) else (if f = 1048573 then ((2 : ℚ) / 274877120511) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 274877120511) else (if f = 74161663 then ((2 : ℚ) / 274877120511) else (if f = 557385727 then ((2 : ℚ) / 274877120511) else (if f = 1073733343 then ((2 : ℚ) / 274877120511) else (0)))))))), ((2 : ℚ) / 274877120511), {205,214}⟩

private def row205 : CertRow :=
  ⟨19, 1114771453, 5986310706507378352962293074805895248510699696029696, {160183,1048573,1994623,33548287,74161663,1073733343,1114771453}, 2147483648, 68719476736, 61, (fun f => if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1048573 then ((2 : ℚ) / 68719476735) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 1073733343 then ((2 : ℚ) / 68719476735) else (if f = 1114771453 then ((2 : ℚ) / 68719476735) else (0)))))))), ((2 : ℚ) / 68719476735), {206,212}⟩

private def row206 : CertRow :=
  ⟨18, 2147477503, 12259964326927110866866776217202473468949912977468817408, {160183,1994623,33548287,74161663,1073733343,1114771453,2147477503}, 4084987904, 32679903232, 61, (fun f => if f = 160183 then ((8043293 : ℚ) / 21109125974065152) else (if f = 1994623 then ((2 : ℚ) / 32679903231) else (if f = 33548287 then ((2 : ℚ) / 32679903231) else (if f = 74161663 then ((2 : ℚ) / 32679903231) else (if f = 1073733343 then ((2 : ℚ) / 32679903231) else (if f = 1114771453 then ((2 : ℚ) / 32679903231) else (if f = 2147477503 then ((2 : ℚ) / 32679903231) else (0)))))))), ((2 : ℚ) / 32679903231), {207,211}⟩

private def row207 : CertRow :=
  ⟨17, 2147483647, 26328072917139296674479506920917608079723773850137277813577744384, {160183,1994623,33548287,74161663,1073733343,1114771453,2147477503,2147483647}, 5248876544, 167964049408, 61, (fun f => if f = 160183 then ((2 : ℚ) / 167964049407) else (if f = 1994623 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 1073733343 then ((2 : ℚ) / 167964049407) else (if f = 1114771453 then ((2 : ℚ) / 167964049407) else (if f = 2147477503 then ((2 : ℚ) / 167964049407) else (if f = 2147483647 then ((2 : ℚ) / 167964049407) else (0))))))))), ((2 : ℚ) / 167964049407), {208,210}⟩

private def row208 : CertRow :=
  ⟨16, 4084987903, 53919893334301279589334030174039261347274288845081144962207220498432, {160183,33548287,74161663,1073733343,1114771453,2147477503,2147483647,4084987903}, 5248876544, 167964049408, 61, (fun f => if f = 160183 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 1073733343 then ((2 : ℚ) / 167964049407) else (if f = 1114771453 then ((2 : ℚ) / 167964049407) else (if f = 2147477503 then ((2 : ℚ) / 167964049407) else (if f = 2147483647 then ((2 : ℚ) / 167964049407) else (if f = 4084987903 then ((2 : ℚ) / 167964049407) else (0))))))))), ((2 : ℚ) / 167964049407), {209}⟩

private def row209 : CertRow :=
  ⟨15, 5248876543, 1766847064778384329583297500742918515827483896875618958121606201292619776, {33548287,74161663,1073733343,1114771453,2147477503,2147483647,4084987903,5248876543}, 0, 0, 0, (fun _ => 0), 0, ∅⟩

private def row210 : CertRow :=
  ⟨16, 5248876543, 862718293348820473429344482784628181556388621521298319395315527974912, {1994623,33548287,74161663,1073733343,1114771453,2147477503,2147483647,5248876543}, 5248876544, 167964049408, 61, (fun f => if f = 1994623 then ((2 : ℚ) / 167964049407) else (if f = 33548287 then ((2 : ℚ) / 167964049407) else (if f = 74161663 then ((2 : ℚ) / 167964049407) else (if f = 1073733343 then ((2 : ℚ) / 167964049407) else (if f = 1114771453 then ((2 : ℚ) / 167964049407) else (if f = 2147477503 then ((2 : ℚ) / 167964049407) else (if f = 2147483647 then ((2 : ℚ) / 167964049407) else (if f = 5248876543 then ((2 : ℚ) / 167964049407) else (0))))))))), ((2 : ℚ) / 167964049407), ∅⟩

private def row211 : CertRow :=
  ⟨17, 4084987903, 25108406941546723055343157692830665664409421777856138051584, {160183,33548287,74161663,1073733343,1114771453,2147477503,4084987903}, 4084987904, 130719612928, 61, (fun f => if f = 160183 then ((8043293 : ℚ) / 21109125974065152) else (if f = 33548287 then ((2 : ℚ) / 130719612927) else (if f = 74161663 then ((2 : ℚ) / 130719612927) else (if f = 1073733343 then ((2 : ℚ) / 130719612927) else (if f = 1114771453 then ((2 : ℚ) / 130719612927) else (if f = 2147477503 then ((2 : ℚ) / 130719612927) else (if f = 4084987903 then ((2 : ℚ) / 130719612927) else (0)))))))), ((2 : ℚ) / 130719612927), ∅⟩

private def row212 : CertRow :=
  ⟨18, 2147483647, 12855504354071922204335696738729300820177623950262342682411008, {160183,1048573,1994623,33548287,74161663,1073733343,1114771453,2147483647}, 4084987904, 32679903232, 61, (fun f => if f = 160183 then ((8043293 : ℚ) / 21109125974065152) else (if f = 1048573 then ((2 : ℚ) / 32679903231) else (if f = 1994623 then ((2 : ℚ) / 32679903231) else (if f = 33548287 then ((2 : ℚ) / 32679903231) else (if f = 74161663 then ((2 : ℚ) / 32679903231) else (if f = 1073733343 then ((2 : ℚ) / 32679903231) else (if f = 1114771453 then ((2 : ℚ) / 32679903231) else (if f = 2147483647 then ((2 : ℚ) / 32679903231) else (0))))))))), ((2 : ℚ) / 32679903231), {213}⟩

private def row213 : CertRow :=
  ⟨17, 4084987903, 26328072917139296674479506920917608079723773850137277813577744384, {160183,1048573,33548287,74161663,1073733343,1114771453,2147483647,4084987903}, 4084987904, 130719612928, 61, (fun f => if f = 160183 then ((8043293 : ℚ) / 21109125974065152) else (if f = 1048573 then ((2 : ℚ) / 130719612927) else (if f = 33548287 then ((2 : ℚ) / 130719612927) else (if f = 74161663 then ((2 : ℚ) / 130719612927) else (if f = 1073733343 then ((2 : ℚ) / 130719612927) else (if f = 1114771453 then ((2 : ℚ) / 130719612927) else (if f = 2147483647 then ((2 : ℚ) / 130719612927) else (if f = 4084987903 then ((2 : ℚ) / 130719612927) else (0))))))))), ((2 : ℚ) / 130719612927), ∅⟩

private def row214 : CertRow :=
  ⟨19, 2147477503, 6129982163463555433433388108601236734474956488734408704, {160183,1994623,33548287,74161663,557385727,1073733343,2147477503}, 2147483648, 17179869184, 61, (fun f => if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 557385727 then ((2 : ℚ) / 17179869183) else (if f = 1073733343 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {215}⟩

private def row215 : CertRow :=
  ⟨18, 2147483647, 13164036458569648337239753460458804039861886925068638906788872192, {160183,1994623,33548287,74161663,557385727,1073733343,2147477503,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 557385727 then ((2 : ℚ) / 68719476735) else (if f = 1073733343 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row216 : CertRow :=
  ⟨20, 1114771453, 187072209578355573530071658587684226515959365500928, {160183,1048573,1994623,33548287,33554167,74161663,1114771453}, 2147477504, 274877120512, 31, (fun f => if f = 160183 then ((49822375 : ℚ) / 130755747702112256) else (if f = 1048573 then ((2 : ℚ) / 274877120511) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 274877120511) else (if f = 33554167 then ((2 : ℚ) / 274877120511) else (if f = 74161663 then ((2 : ℚ) / 274877120511) else (if f = 1114771453 then ((2 : ℚ) / 274877120511) else (0)))))))), ((2 : ℚ) / 274877120511), {217}⟩

private def row217 : CertRow :=
  ⟨19, 2147477503, 383123885216472214589586756787577295904684780545900544, {160183,1994623,33548287,33554167,74161663,1114771453,2147477503}, 2147483648, 17179869184, 61, (fun f => if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 33554167 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 1114771453 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (0)))))))), ((2 : ℚ) / 17179869183), {218}⟩

private def row218 : CertRow :=
  ⟨18, 2147483647, 822752278660603021077484591278675252491367932816789931674304512, {160183,1994623,33548287,33554167,74161663,1114771453,2147477503,2147483647}, 2147483648, 68719476736, 61, (fun f => if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 68719476735) else (if f = 33554167 then ((2 : ℚ) / 68719476735) else (if f = 74161663 then ((2 : ℚ) / 68719476735) else (if f = 1114771453 then ((2 : ℚ) / 68719476735) else (if f = 2147477503 then ((2 : ℚ) / 68719476735) else (if f = 2147483647 then ((2 : ℚ) / 68719476735) else (0))))))))), ((2 : ℚ) / 68719476735), ∅⟩

private def row219 : CertRow :=
  ⟨20, 2147477503, 191561942608236107294793378393788647952342390272950272, {160183,1994623,33548287,33554167,74161663,557385727,2147477503}, 2147477504, 68719280128, 31, (fun f => if f = 160183 then ((18331813 : ℚ) / 48110711614013440) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 68719280127) else (if f = 33554167 then ((2 : ℚ) / 68719280127) else (if f = 74161663 then ((2 : ℚ) / 68719280127) else (if f = 557385727 then ((2 : ℚ) / 68719280127) else (if f = 2147477503 then ((2 : ℚ) / 68719280127) else (0)))))))), ((2 : ℚ) / 68719280127), ∅⟩

private def row220 : CertRow :=
  ⟨21, 1073733343, 1461501637330902918203684832716283019655932542976, {127,2143,160183,1048573,1994623,33548287,74161663,1073733343}, 1123549184, 35953573888, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((2 : ℚ) / 35953573887) else (if f = 160183 then ((12170321 : ℚ) / 31940256202752000) else (if f = 1048573 then ((16468751 : ℚ) / 17683136129269760) else (if f = 1994623 then ((1145633 : ℚ) / 2339948472565760) else (if f = 33548287 then ((2 : ℚ) / 35953573887) else (if f = 74161663 then ((2 : ℚ) / 35953573887) else (if f = 1073733343 then ((2 : ℚ) / 35953573887) else (0))))))))), ((2 : ℚ) / 35953573887), {221}⟩

private def row221 : CertRow :=
  ⟨20, 1123549183, 766247770432944429179173513575154591809369561091801088, {127,160183,1048573,1994623,33548287,74161663,1073733343,1123549183}, 2147477504, 68719280128, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 160183 then ((18331813 : ℚ) / 48110711614013440) else (if f = 1048573 then ((2 : ℚ) / 68719280127) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 68719280127) else (if f = 74161663 then ((2 : ℚ) / 68719280127) else (if f = 1073733343 then ((2 : ℚ) / 68719280127) else (if f = 1123549183 then ((2 : ℚ) / 68719280127) else (0))))))))), ((2 : ℚ) / 68719280127), {222}⟩

private def row222 : CertRow :=
  ⟨19, 2147477503, 1569275433846670190958947355801916604025588861116008628224, {127,160183,1994623,33548287,74161663,1073733343,1123549183,2147477503}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 1073733343 then ((2 : ℚ) / 17179869183) else (if f = 1123549183 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (0))))))))), ((2 : ℚ) / 17179869183), {223}⟩

private def row223 : CertRow :=
  ⟨18, 2147483647, 3369993333393829974333376885877453834204643052817571560137951281152, {127,160183,1994623,33548287,74161663,1073733343,1123549183,2147477503,2147483647}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 1073733343 then ((2 : ℚ) / 17179869183) else (if f = 1123549183 then ((2 : ℚ) / 17179869183) else (if f = 2147477503 then ((2 : ℚ) / 17179869183) else (if f = 2147483647 then ((2 : ℚ) / 17179869183) else (0)))))))))), ((2 : ℚ) / 17179869183), ∅⟩

private def row224 : CertRow :=
  ⟨21, 1123549183, 23945242826029513411849172299223580994042798784118784, {127,160183,1048573,1994623,33548287,33554167,74161663,1123549183}, 1123549184, 35953573888, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 160183 then ((12170321 : ℚ) / 31940256202752000) else (if f = 1048573 then ((16468751 : ℚ) / 17683136129269760) else (if f = 1994623 then ((1145633 : ℚ) / 2339948472565760) else (if f = 33548287 then ((2 : ℚ) / 35953573887) else (if f = 33554167 then ((2 : ℚ) / 35953573887) else (if f = 74161663 then ((2 : ℚ) / 35953573887) else (if f = 1123549183 then ((2 : ℚ) / 35953573887) else (0))))))))), ((2 : ℚ) / 35953573887), ∅⟩

private def row225 : CertRow :=
  ⟨21, 2147477503, 93536104789177786765035829293842113257979682750464, {127,2143,160183,1994623,33548287,33554167,74161663,2147477503}, 2147477504, 17179820032, 31, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((2 : ℚ) / 17179820031) else (if f = 160183 then ((646633 : ℚ) / 1697048392491008) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179820031) else (if f = 33554167 then ((2 : ℚ) / 17179820031) else (if f = 74161663 then ((2 : ℚ) / 17179820031) else (if f = 2147477503 then ((2 : ℚ) / 17179820031) else (0))))))))), ((2 : ℚ) / 17179820031), ∅⟩

private def row226 : CertRow :=
  ⟨21, 2147483647, 98079714615416886934934209737619787751599303819750539264, {127,2143,160183,1048573,1994623,33548287,33554167,74161663,2147483647}, 2147483648, 17179869184, 61, (fun f => if f = 127 then ((1 : ℚ) / 2130706431) else (if f = 2143 then ((2 : ℚ) / 17179869183) else (if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1048573 then ((2 : ℚ) / 17179869183) else (if f = 1994623 then ((1 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 17179869183) else (if f = 33554167 then ((2 : ℚ) / 17179869183) else (if f = 74161663 then ((2 : ℚ) / 17179869183) else (if f = 2147483647 then ((2 : ℚ) / 17179869183) else (0)))))))))), ((2 : ℚ) / 17179869183), ∅⟩

private def row227 : CertRow :=
  ⟨22, 147164551, 713623846352979940529142984724747568191373312, {2143,160183,1048573,1994623,33548287,33554167,147164551}, 255311744, 2042493952, 31, (fun f => if f = 2143 then ((245663 : ℚ) / 138007231348736) else (if f = 160183 then ((2 : ℚ) / 2042493951) else (if f = 1048573 then ((2 : ℚ) / 2042493951) else (if f = 1994623 then ((2 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 2042493951) else (if f = 33554167 then ((1 : ℚ) / 536866671) else (if f = 147164551 then ((2 : ℚ) / 2042493951) else (0)))))))), ((2 : ℚ) / 2042493951), {228}⟩

private def row228 : CertRow :=
  ⟨21, 255311743, 91343852333181432387730302044767688728495783936, {2143,160183,1048573,33548287,33554167,147164551,255311743}, 255311744, 8169975808, 31, (fun f => if f = 2143 then ((245663 : ℚ) / 138007231348736) else (if f = 160183 then ((1 : ℚ) / 2624438271) else (if f = 1048573 then ((6756403 : ℚ) / 7254611718471680) else (if f = 33548287 then ((2 : ℚ) / 8169975807) else (if f = 33554167 then ((1 : ℚ) / 536866671) else (if f = 147164551 then ((2 : ℚ) / 8169975807) else (if f = 255311743 then ((2 : ℚ) / 8169975807) else (0)))))))), ((2 : ℚ) / 8169975807), ∅⟩

private def row229 : CertRow :=
  ⟨22, 255311743, 11417981541647679048466287755595961091061972992, {127,2143,144847,160183,1048573,33548287,33554167,255311743}, 255311744, 2042493952, 31, (fun f => if f = 127 then ((2162245 : ℚ) / 1195861826450432) else (if f = 2143 then ((245663 : ℚ) / 138007231348736) else (if f = 144847 then ((760557 : ℚ) / 451233380734208) else (if f = 160183 then ((2 : ℚ) / 2042493951) else (if f = 1048573 then ((2 : ℚ) / 2042493951) else (if f = 33548287 then ((2 : ℚ) / 2042493951) else (if f = 33554167 then ((1 : ℚ) / 536866671) else (if f = 255311743 then ((2 : ℚ) / 2042493951) else (0))))))))), ((2 : ℚ) / 2042493951), ∅⟩

private def row230 : CertRow :=
  ⟨24, 33554167, 43556142965880123323311949751266331066368, {127,2143,16381,144847,160183,1048573,1994623,33554167}, 66572384, 2130316288, 31, (fun f => if f = 127 then ((309375774305557 : ℚ) / 171104883359830984928256) else (if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 16381 then ((2 : ℚ) / 2130316287) else (if f = 144847 then ((19532029 : ℚ) / 724263866436096) else (if f = 160183 then ((2 : ℚ) / 2130316287) else (if f = 1048573 then ((2 : ℚ) / 2130316287) else (if f = 1994623 then ((5307431 : ℚ) / 677524727077376) else (if f = 33554167 then ((751121 : ℚ) / 403251830788096) else (0))))))))), ((2 : ℚ) / 2130316287), {231}⟩

private def row231 : CertRow :=
  ⟨23, 66572383, 1393796574908163946345982392040522594123776, {2143,144847,160183,1048573,1994623,33554167,66572383}, 74161664, 593293312, 31, (fun f => if f = 2143 then ((2 : ℚ) / 593293311) else (if f = 144847 then ((2 : ℚ) / 593293311) else (if f = 160183 then ((2 : ℚ) / 593293311) else (if f = 1048573 then ((2 : ℚ) / 593293311) else (if f = 1994623 then ((1 : ℚ) / 127655871) else (if f = 33554167 then ((2 : ℚ) / 593293311) else (if f = 66572383 then ((2 : ℚ) / 593293311) else (0)))))))), ((2 : ℚ) / 593293311), {232}⟩

private def row232 : CertRow :=
  ⟨22, 74161663, 713623846352979940529142984724747568191373312, {2143,160183,1048573,1994623,33554167,66572383,74161663}, 74161664, 2373173248, 31, (fun f => if f = 2143 then ((1 : ℚ) / 561774591) else (if f = 160183 then ((2 : ℚ) / 2373173247) else (if f = 1048573 then ((1 : ℚ) / 1073738751) else (if f = 1994623 then ((1 : ℚ) / 127655871) else (if f = 33554167 then ((1 : ℚ) / 536866671) else (if f = 66572383 then ((2 : ℚ) / 2373173247) else (if f = 74161663 then ((2 : ℚ) / 2373173247) else (0)))))))), ((2 : ℚ) / 2373173247), ∅⟩

private def row233 : CertRow :=
  ⟨27, 1281463, 5316911983139663491615228241121378304, {127,2143,15583,16381,131071,144847,524287,1281463}, 1994624, 63827968, 31, (fun f => if f = 127 then ((2 : ℚ) / 63827967) else (if f = 2143 then ((2 : ℚ) / 63827967) else (if f = 15583 then ((2 : ℚ) / 63827967) else (if f = 16381 then ((733183 : ℚ) / 12298516487168) else (if f = 131071 then ((20975375 : ℚ) / 43988193050624) else (if f = 144847 then ((2 : ℚ) / 63827967) else (if f = 524287 then ((3305231 : ℚ) / 27726231019520) else (if f = 1281463 then ((2 : ℚ) / 63827967) else (0))))))))), ((2 : ℚ) / 63827967), {234}⟩

private def row234 : CertRow :=
  ⟨26, 1994623, 680564733841876926926749214863536422912, {127,2143,16381,131071,144847,524287,1281463,1994623}, 4194272, 134216704, 31, (fun f => if f = 127 then ((132095 : ℚ) / 4363619926272) else (if f = 2143 then ((2 : ℚ) / 134216703) else (if f = 16381 then ((1 : ℚ) / 16774143) else (if f = 131071 then ((1 : ℚ) / 33554175) else (if f = 144847 then ((1 : ℚ) / 37080831) else (if f = 524287 then ((1 : ℚ) / 8388591) else (if f = 1281463 then ((2 : ℚ) / 134216703) else (if f = 1994623 then ((2 : ℚ) / 134216703) else (0))))))))), ((2 : ℚ) / 134216703), {235}⟩

private def row235 : CertRow :=
  ⟨25, 4194271, 21778071482940061661655974875633165533184, {127,2143,16381,144847,524287,1281463,1994623,4194271}, 16777216, 134217728, 31, (fun f => if f = 127 then ((2 : ℚ) / 134217727) else (if f = 2143 then ((2 : ℚ) / 134217727) else (if f = 16381 then ((3161083 : ℚ) / 53024458276864) else (if f = 144847 then ((1 : ℚ) / 37080831) else (if f = 524287 then ((2 : ℚ) / 134217727) else (if f = 1281463 then ((2 : ℚ) / 134217727) else (if f = 1994623 then ((2 : ℚ) / 134217727) else (if f = 4194271 then ((1 : ℚ) / 16777083) else (0))))))))), ((2 : ℚ) / 134217727), {236}⟩

private def row236 : CertRow :=
  ⟨24, 16777183, 696898287454081973172991196020261297061888, {127,2143,16381,144847,1281463,1994623,4194271,16777183}, 16777184, 536869888, 31, (fun f => if f = 127 then ((2 : ℚ) / 536869887) else (if f = 2143 then ((2 : ℚ) / 536869887) else (if f = 16381 then ((1 : ℚ) / 16774143) else (if f = 144847 then ((5815533 : ℚ) / 215644796347904) else (if f = 1281463 then ((2913161 : ℚ) / 238918911297536) else (if f = 1994623 then ((2326039 : ℚ) / 296932534524928) else (if f = 4194271 then ((21096063 : ℚ) / 353930399924224) else (if f = 16777183 then ((2 : ℚ) / 536869887) else (0))))))))), ((2 : ℚ) / 536869887), ∅⟩

private def row237 : CertRow :=
  ⟨27, 1994623, 85070591730234615865843651857942052864, {127,2143,16381,131071,144847,160183,524287,1994623}, 1994624, 63827968, 31, (fun f => if f = 127 then ((2 : ℚ) / 63827967) else (if f = 2143 then ((2 : ℚ) / 63827967) else (if f = 16381 then ((733183 : ℚ) / 12298516487168) else (if f = 131071 then ((20975375 : ℚ) / 43988193050624) else (if f = 144847 then ((2 : ℚ) / 63827967) else (if f = 160183 then ((2 : ℚ) / 63827967) else (if f = 524287 then ((3305231 : ℚ) / 27726231019520) else (if f = 1994623 then ((2 : ℚ) / 63827967) else (0))))))))), ((2 : ℚ) / 63827967), ∅⟩

private def row238 : CertRow :=
  ⟨30, 160183, 79228162514264337593543950336, {11,127,823,2143,15583,16381,131071,160183}, 524288, 4194304, 31, (fun f => if f = 11 then ((385949 : ℚ) / 167949678827) else (if f = 127 then ((2 : ℚ) / 4194303) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 2143 then ((2 : ℚ) / 4194303) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 4194303) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 160183 then ((1 : ℚ) / 640731) else (0))))))))), ((2 : ℚ) / 4194303), {239}⟩

private def row239 : CertRow :=
  ⟨29, 524287, 41538374868278621028243970633760768, {11,127,823,2143,15583,16381,131071,160183,524287}, 720764, 5766112, 31, (fun f => if f = 11 then ((263975 : ℚ) / 269687872736) else (if f = 127 then ((2 : ℚ) / 5766111) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 2143 then ((2 : ℚ) / 5766111) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 5766111) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 160183 then ((1 : ℚ) / 640731) else (if f = 524287 then ((1 : ℚ) / 524286) else (0)))))))))), ((2 : ℚ) / 5766111), {240}⟩

private def row240 : CertRow :=
  ⟨28, 720763, 166153499473114484112975882535043072, {127,823,2143,15583,131071,160183,524287,720763}, 720764, 23064448, 31, (fun f => if f = 127 then ((2 : ℚ) / 23064447) else (if f = 823 then ((1 : ℚ) / 842751) else (if f = 2143 then ((2 : ℚ) / 23064447) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 131071 then ((1 : ℚ) / 2097135) else (if f = 160183 then ((1 : ℚ) / 640731) else (if f = 524287 then ((1 : ℚ) / 524286) else (if f = 720763 then ((2 : ℚ) / 23064447) else (0))))))))), ((2 : ℚ) / 23064447), ∅⟩

private def row241 : CertRow :=
  ⟨31, 144847, 1208925819614629174706176, {127,2143,15583,16381,20023,144847}, 160184, 1281472, 19, (fun f => if f = 127 then ((2 : ℚ) / 1281471) else (if f = 2143 then ((2 : ℚ) / 1281471) else (if f = 15583 then ((2 : ℚ) / 1281471) else (if f = 16381 then ((2 : ℚ) / 1281471) else (if f = 20023 then ((2 : ℚ) / 1281471) else (if f = 144847 then ((2 : ℚ) / 1281471) else (0))))))), ((2 : ℚ) / 1281471), {242}⟩

private def row242 : CertRow :=
  ⟨30, 160183, 9671406556917033397649408, {127,2143,15583,16381,144847,160183}, 160184, 5125888, 19, (fun f => if f = 127 then ((2 : ℚ) / 5125887) else (if f = 2143 then ((2 : ℚ) / 5125887) else (if f = 15583 then ((1 : ℚ) / 997311) else (if f = 16381 then ((2 : ℚ) / 5125887) else (if f = 144847 then ((2 : ℚ) / 5125887) else (if f = 160183 then ((1 : ℚ) / 640731) else (0))))))), ((2 : ℚ) / 5125887), ∅⟩

private def row243 : CertRow :=
  ⟨31, 160183, 604462909807314587353088, {11,127,823,2143,15583,16381,160183}, 160184, 1281472, 19, (fun f => if f = 11 then ((2 : ℚ) / 1281471) else (if f = 127 then ((2 : ℚ) / 1281471) else (if f = 823 then ((2 : ℚ) / 1281471) else (if f = 2143 then ((2 : ℚ) / 1281471) else (if f = 15583 then ((2 : ℚ) / 1281471) else (if f = 16381 then ((2 : ℚ) / 1281471) else (if f = 160183 then ((1 : ℚ) / 640731) else (0)))))))), ((2 : ℚ) / 1281471), ∅⟩

private def row244 : CertRow :=
  ⟨33, 20023, 37778931862957161709568, {11,127,823,2143,8191,15583,20023}, 20024, 640768, 17, (fun f => if f = 11 then ((182159 : ℚ) / 10069653405) else (if f = 127 then ((2 : ℚ) / 640767) else (if f = 823 then ((2 : ℚ) / 640767) else (if f = 2143 then ((2 : ℚ) / 640767) else (if f = 8191 then ((1 : ℚ) / 131055) else (if f = 15583 then ((2 : ℚ) / 640767) else (if f = 20023 then ((1 : ℚ) / 80091) else (0)))))))), ((2 : ℚ) / 640767), ∅⟩

private def row245 : CertRow :=
  ⟨34, 16381, 295147905179352825856, {11,127,487,823,2143,2503,16381}, 20024, 160192, 17, (fun f => if f = 11 then ((2 : ℚ) / 160191) else (if f = 127 then ((2 : ℚ) / 160191) else (if f = 487 then ((2 : ℚ) / 160191) else (if f = 823 then ((2 : ℚ) / 160191) else (if f = 2143 then ((2 : ℚ) / 160191) else (if f = 2503 then ((2 : ℚ) / 160191) else (if f = 16381 then ((2 : ℚ) / 160191) else (0)))))))), ((2 : ℚ) / 160191), {246}⟩

private def row246 : CertRow :=
  ⟨33, 20023, 2361183241434822606848, {11,127,487,823,2143,16381,20023}, 20024, 640768, 17, (fun f => if f = 11 then ((6369799 : ℚ) / 315130022784) else (if f = 127 then ((2 : ℚ) / 640767) else (if f = 487 then ((2 : ℚ) / 640767) else (if f = 823 then ((2 : ℚ) / 640767) else (if f = 2143 then ((2 : ℚ) / 640767) else (if f = 16381 then ((2 : ℚ) / 640767) else (if f = 20023 then ((1 : ℚ) / 80091) else (0)))))))), ((2 : ℚ) / 640767), ∅⟩

private def row247 : CertRow :=
  ⟨37, 2503, 562949953421312, {11,67,127,487,823,2503}, 2504, 80128, 13, (fun f => if f = 11 then ((2 : ℚ) / 80127) else (if f = 67 then ((1 : ℚ) / 17151) else (if f = 127 then ((2 : ℚ) / 80127) else (if f = 487 then ((1 : ℚ) / 7791) else (if f = 823 then ((2 : ℚ) / 80127) else (if f = 2503 then ((1 : ℚ) / 10011) else (0))))))), ((2 : ℚ) / 80127), ∅⟩

private def row248 : CertRow :=
  ⟨39, 823, 8796093022208, {11,61,67,127,313,823}, 824, 105472, 13, (fun f => if f = 11 then ((2 : ℚ) / 105471) else (if f = 61 then ((1 : ℚ) / 975) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 127 then ((2 : ℚ) / 105471) else (if f = 313 then ((1 : ℚ) / 1251) else (if f = 823 then ((2 : ℚ) / 105471) else (0))))))), ((2 : ℚ) / 105471), ∅⟩

private def row249 : CertRow :=
  ⟨40, 487, 4398046511104, {11,67,103,127,157,487}, 488, 15616, 13, (fun f => if f = 11 then ((2 : ℚ) / 15615) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 103 then ((1 : ℚ) / 411) else (if f = 127 then ((2 : ℚ) / 15615) else (if f = 157 then ((1 : ℚ) / 2511) else (if f = 487 then ((1 : ℚ) / 7791) else (0))))))), ((2 : ℚ) / 15615), ∅⟩

private def row250 : CertRow :=
  ⟨43, 127, 34359738368, {11,13,61,67,79,127}, 128, 4096, 13, (fun f => if f = 11 then ((182 : ℚ) / 78945) else (if f = 13 then ((1 : ℚ) / 831) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 79 then ((1 : ℚ) / 78) else (if f = 127 then ((2 : ℚ) / 4095) else (0))))))), ((2 : ℚ) / 4095), ∅⟩

private def row251 : CertRow :=
  ⟨44, 103, 134217728, {5,11,61,67,103}, 110, 3520, 7, (fun f => if f = 5 then ((1027 : ℚ) / 256887) else (if f = 11 then ((2 : ℚ) / 3519) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((1 : ℚ) / 1071) else (if f = 103 then ((1 : ℚ) / 411) else (0)))))), ((2 : ℚ) / 3519), {252}⟩

private def row252 : CertRow :=
  ⟨43, 109, 268435456, {61,67,103,109}, 128, 1024, 13, (fun f => if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((2 : ℚ) / 1023) else (if f = 103 then ((1 : ℚ) / 411) else (if f = 109 then ((2 : ℚ) / 1023) else (0))))), ((2 : ℚ) / 1023), {253}⟩

private def row253 : CertRow :=
  ⟨42, 127, 34359738368, {61,67,103,109,127}, 128, 1024, 13, (fun f => if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((2 : ℚ) / 1023) else (if f = 103 then ((1 : ℚ) / 411) else (if f = 109 then ((2 : ℚ) / 1023) else (if f = 127 then ((2 : ℚ) / 1023) else (0)))))), ((2 : ℚ) / 1023), ∅⟩

private def row254 : CertRow :=
  ⟨44, 109, 33554432, {13,61,67,109}, 110, 1024, 7, (fun f => if f = 13 then ((2 : ℚ) / 1023) else (if f = 61 then ((1 : ℚ) / 243) else (if f = 67 then ((2 : ℚ) / 1023) else (if f = 109 then ((2 : ℚ) / 1023) else (0))))), ((2 : ℚ) / 1023), ∅⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def row : ℕ → CertRow
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | 16 => row16
  | 17 => row17
  | 18 => row18
  | 19 => row19
  | 20 => row20
  | 21 => row21
  | 22 => row22
  | 23 => row23
  | 24 => row24
  | 25 => row25
  | 26 => row26
  | 27 => row27
  | 28 => row28
  | 29 => row29
  | 30 => row30
  | 31 => row31
  | 32 => row32
  | 33 => row33
  | 34 => row34
  | 35 => row35
  | 36 => row36
  | 37 => row37
  | 38 => row38
  | 39 => row39
  | 40 => row40
  | 41 => row41
  | 42 => row42
  | 43 => row43
  | 44 => row44
  | 45 => row45
  | 46 => row46
  | 47 => row47
  | 48 => row48
  | 49 => row49
  | 50 => row50
  | 51 => row51
  | 52 => row52
  | 53 => row53
  | 54 => row54
  | 55 => row55
  | 56 => row56
  | 57 => row57
  | 58 => row58
  | 59 => row59
  | 60 => row60
  | 61 => row61
  | 62 => row62
  | 63 => row63
  | 64 => row64
  | 65 => row65
  | 66 => row66
  | 67 => row67
  | 68 => row68
  | 69 => row69
  | 70 => row70
  | 71 => row71
  | 72 => row72
  | 73 => row73
  | 74 => row74
  | 75 => row75
  | 76 => row76
  | 77 => row77
  | 78 => row78
  | 79 => row79
  | 80 => row80
  | 81 => row81
  | 82 => row82
  | 83 => row83
  | 84 => row84
  | 85 => row85
  | 86 => row86
  | 87 => row87
  | 88 => row88
  | 89 => row89
  | 90 => row90
  | 91 => row91
  | 92 => row92
  | 93 => row93
  | 94 => row94
  | 95 => row95
  | 96 => row96
  | 97 => row97
  | 98 => row98
  | 99 => row99
  | 100 => row100
  | 101 => row101
  | 102 => row102
  | 103 => row103
  | 104 => row104
  | 105 => row105
  | 106 => row106
  | 107 => row107
  | 108 => row108
  | 109 => row109
  | 110 => row110
  | 111 => row111
  | 112 => row112
  | 113 => row113
  | 114 => row114
  | 115 => row115
  | 116 => row116
  | 117 => row117
  | 118 => row118
  | 119 => row119
  | 120 => row120
  | 121 => row121
  | 122 => row122
  | 123 => row123
  | 124 => row124
  | 125 => row125
  | 126 => row126
  | 127 => row127
  | 128 => row128
  | 129 => row129
  | 130 => row130
  | 131 => row131
  | 132 => row132
  | 133 => row133
  | 134 => row134
  | 135 => row135
  | 136 => row136
  | 137 => row137
  | 138 => row138
  | 139 => row139
  | 140 => row140
  | 141 => row141
  | 142 => row142
  | 143 => row143
  | 144 => row144
  | 145 => row145
  | 146 => row146
  | 147 => row147
  | 148 => row148
  | 149 => row149
  | 150 => row150
  | 151 => row151
  | 152 => row152
  | 153 => row153
  | 154 => row154
  | 155 => row155
  | 156 => row156
  | 157 => row157
  | 158 => row158
  | 159 => row159
  | 160 => row160
  | 161 => row161
  | 162 => row162
  | 163 => row163
  | 164 => row164
  | 165 => row165
  | 166 => row166
  | 167 => row167
  | 168 => row168
  | 169 => row169
  | 170 => row170
  | 171 => row171
  | 172 => row172
  | 173 => row173
  | 174 => row174
  | 175 => row175
  | 176 => row176
  | 177 => row177
  | 178 => row178
  | 179 => row179
  | 180 => row180
  | 181 => row181
  | 182 => row182
  | 183 => row183
  | 184 => row184
  | 185 => row185
  | 186 => row186
  | 187 => row187
  | 188 => row188
  | 189 => row189
  | 190 => row190
  | 191 => row191
  | 192 => row192
  | 193 => row193
  | 194 => row194
  | 195 => row195
  | 196 => row196
  | 197 => row197
  | 198 => row198
  | 199 => row199
  | 200 => row200
  | 201 => row201
  | 202 => row202
  | 203 => row203
  | 204 => row204
  | 205 => row205
  | 206 => row206
  | 207 => row207
  | 208 => row208
  | 209 => row209
  | 210 => row210
  | 211 => row211
  | 212 => row212
  | 213 => row213
  | 214 => row214
  | 215 => row215
  | 216 => row216
  | 217 => row217
  | 218 => row218
  | 219 => row219
  | 220 => row220
  | 221 => row221
  | 222 => row222
  | 223 => row223
  | 224 => row224
  | 225 => row225
  | 226 => row226
  | 227 => row227
  | 228 => row228
  | 229 => row229
  | 230 => row230
  | 231 => row231
  | 232 => row232
  | 233 => row233
  | 234 => row234
  | 235 => row235
  | 236 => row236
  | 237 => row237
  | 238 => row238
  | 239 => row239
  | 240 => row240
  | 241 => row241
  | 242 => row242
  | 243 => row243
  | 244 => row244
  | 245 => row245
  | 246 => row246
  | 247 => row247
  | 248 => row248
  | 249 => row249
  | 250 => row250
  | 251 => row251
  | 252 => row252
  | 253 => row253
  | 254 => row254
  | _ => row0

private def Family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  ∃ i : Fin 255, l = (row i.val).depth ∧ b = (row i.val).lower ∧
    c = 0 ∧ D = (row i.val).denom ∧ X = (row i.val).support

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private instance (l b c D : ℕ) (X : Finset ℕ) : Decidable (Family l b c D X) := by
  unfold Family
  infer_instance


set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def NextFamily (r : CertRow) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  ∃ i ∈ r.nextIndices, i < 255 ∧
    l = (row i).depth ∧ b = (row i).lower ∧ c = 0 ∧
    D = (row i).denom ∧ X = (row i).support

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private instance (r : CertRow) (l b c D : ℕ) (X : Finset ℕ) :
    Decidable (NextFamily r l b c D X) := by
  unfold NextFamily
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private theorem nextFamily_family {r : CertRow} {l b c D : ℕ} {X : Finset ℕ}
    (h : NextFamily r l b c D X) : Family l b c D X := by
  rcases h with ⟨i, _, hi, hstate⟩
  exact ⟨⟨i, hi⟩, hstate⟩

private def value (k j : ℕ) (U : Finset ℕ) : ℕ :=
  2^k * 3^j * (∏ f ∈ U, f) - 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private theorem value_one_le {k j : ℕ} {U : Finset ℕ} (hk : 1 ≤ k) :
    value 1 j U ≤ value k j U := by
  have hp : (2:ℕ)^1 ≤ 2^k := pow_le_pow_right' (by decide) hk
  exact Nat.sub_le_sub_right
    (Nat.mul_le_mul_right (∏ f ∈ U, f) (Nat.mul_le_mul_right (3^j) hp)) 1

private def Step (W : ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop)
    (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1) * (∏ f ∈ X, f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ → ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f ∈ X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q := 2^k.val-1; q < z ∨ ¬q.Prime ∨ q ∈ ({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U ∈ X.powerset, let q := value 1 j.val U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q % 2097152 = 1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U ∈ X.powerset,
    let q := value k.val j.val U
    1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val ≠ 0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑ f ∈ U, cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) + 8/(3*((2:ℚ)^e-2)) +
    ((c:ℚ)*rate + ∑ f ∈ X, cost f) < 1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U ∈ X.powerset,
    let y := value k.val j.val U
    1 ≤ k.val → b < y → y < z → y.Prime → y ∉ ({23,137,547}:Finset ℕ) →
    W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

private def Good (r : CertRow) : Prop :=
  0 < r.depth ∧
  (let K := 3^(0+1) * (∏ f ∈ r.support, f)
   2*K ≤ r.denom ∨
   2 ≤ r.exponent ∧ 2 ≤ r.horizon ∧ ((r.denom:ℚ)/K)/2 ≤ 1 ∧
   2/((r.horizon:ℚ)-1) ≤ r.rate ∧
   (∀ f ∈ r.support, 2/((r.horizon:ℚ)-1) ≤ r.cost f) ∧
   (∀ k : Fin r.exponent, let q := 2^k.val-1;
     q < r.cutoff ∨ CompositeReceipt q ∨ q ∈ ({23,137,547}:Finset ℕ)) ∧
   (∀ j : Fin 2, ∀ U ∈ r.support.powerset, let q := value 1 j.val U
     1 ≤ j.val → min (r.lower+1) r.cutoff ≤ q →
     q ≤ max (r.cutoff-1) r.horizon → q % 2097152 = 1 → CompositeReceipt q) ∧
   (∀ U ∈ r.support.powerset, ∀ j : Fin 1,
     r.horizon < value 1 j.val U ∨
     ∀ k : Fin ((r.horizon+1).log2+1), let q := value k.val j.val U
       1 ≤ k.val → r.cutoff ≤ q → q ≤ r.horizon → j.val ≠ 0 ∨ U.Nonempty →
       CompositeReceipt q ∨ 2/((q:ℚ)-1) ≤ (j.val:ℚ)*r.rate + ∑ f ∈ U, r.cost f) ∧
   (1:ℚ)/(max 2097153 (min r.horizon (6*r.cutoff-1)):ℕ) +
     8/(3*((2:ℚ)^r.exponent-2)) + ((0:ℚ)*r.rate + ∑ f ∈ r.support, r.cost f) <
       1-((r.denom:ℚ)/K)/2-1/(2:ℚ)^100 ∧
   ∀ U ∈ r.support.powerset, ∀ j : Fin 1,
     r.cutoff ≤ value 1 j.val U ∨
     ∀ k : Fin ((r.cutoff+1).log2+1), let y := value k.val j.val U
       1 ≤ k.val → r.lower < y → y < r.cutoff → y ∉ ({23,137,547}:Finset ℕ) →
       CompositeReceipt y ∨
       NextFamily r (r.depth-1) y (0-j.val) (r.denom*2^k.val) (insert y (r.support \ U)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private instance (r : CertRow) : Decidable (Good r) := by
  unfold Good
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private theorem good_step {r : CertRow} (hg : Good r) :
    Step Family (r.depth-1) r.lower 0 r.denom r.support := by
  rcases hg with ⟨_, ht | ⟨he, hH, ha, hr, hc, hm, hs, hq, htail, hnext⟩⟩
  · exact Or.inl ht
  · refine Or.inr ⟨r.cutoff, r.horizon, r.exponent, r.cost, r.rate,
      he, hH, ha, hr, hc, ?_, ?_, ?_, htail, ?_⟩
    · intro k
      rcases hm k with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (receipt_not_prime h))
      · exact Or.inr (Or.inr h)
    · intro j U hU
      dsimp only
      intro hj hlo hhi hmod
      exact receipt_not_prime (hs j U hU hj hlo hhi hmod)
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp hnonempty
      rcases hq U hU j with hprune | hchecks
      · have hmono : value 1 j.val U ≤ value k.val j.val U := value_one_le hk
        omega
      · rcases hchecks k hk hlo hhi hnonempty with hn | hbound
        · exact (receipt_not_prime hn hp).elim
        · exact hbound
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp hex
      rcases hnext U hU j with hprune | hchecks
      · have hmono : value 1 j.val U ≤ value k.val j.val U := value_one_le hk
        omega
      · rcases hchecks k hk hlo hhi hex with hn | hchild
        · exact (receipt_not_prime hn hp).elim
        · exact nextFamily_family hchild

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good0 : Good row0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good1 : Good row1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good2 : Good row2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good3 : Good row3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good4 : Good row4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good5 : Good row5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good6 : Good row6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good7 : Good row7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good8 : Good row8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good9 : Good row9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good10 : Good row10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good11 : Good row11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good12 : Good row12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good13 : Good row13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good14 : Good row14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good15 : Good row15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good16 : Good row16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good17 : Good row17 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good18 : Good row18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good19 : Good row19 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good20 : Good row20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good21 : Good row21 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good22 : Good row22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good23 : Good row23 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good24 : Good row24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good25 : Good row25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good26 : Good row26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good27 : Good row27 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good28 : Good row28 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good29 : Good row29 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good30 : Good row30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good31 : Good row31 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good32 : Good row32 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good33 : Good row33 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good34 : Good row34 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good35 : Good row35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good36 : Good row36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good37 : Good row37 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good38 : Good row38 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good39 : Good row39 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good40 : Good row40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good41 : Good row41 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good42 : Good row42 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good43 : Good row43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good44 : Good row44 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good45 : Good row45 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good46 : Good row46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good47 : Good row47 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good48 : Good row48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good49 : Good row49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good50 : Good row50 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good51 : Good row51 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good52 : Good row52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good53 : Good row53 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good54 : Good row54 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good55 : Good row55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good56 : Good row56 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good57 : Good row57 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good58 : Good row58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good59 : Good row59 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good60 : Good row60 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good61 : Good row61 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good62 : Good row62 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good63 : Good row63 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good64 : Good row64 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good65 : Good row65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good66 : Good row66 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good67 : Good row67 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good68 : Good row68 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good69 : Good row69 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good70 : Good row70 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good71 : Good row71 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good72 : Good row72 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good73 : Good row73 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good74 : Good row74 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good75 : Good row75 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good76 : Good row76 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good77 : Good row77 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good78 : Good row78 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good79 : Good row79 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good80 : Good row80 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good81 : Good row81 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good82 : Good row82 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good83 : Good row83 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good84 : Good row84 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good85 : Good row85 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good86 : Good row86 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good87 : Good row87 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good88 : Good row88 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good89 : Good row89 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good90 : Good row90 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good91 : Good row91 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good92 : Good row92 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good93 : Good row93 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good94 : Good row94 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good95 : Good row95 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good96 : Good row96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good97 : Good row97 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good98 : Good row98 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good99 : Good row99 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good100 : Good row100 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good101 : Good row101 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good102 : Good row102 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good103 : Good row103 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good104 : Good row104 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good105 : Good row105 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good106 : Good row106 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good107 : Good row107 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good108 : Good row108 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good109 : Good row109 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good110 : Good row110 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good111 : Good row111 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good112 : Good row112 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good113 : Good row113 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good114 : Good row114 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good115 : Good row115 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good116 : Good row116 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good117 : Good row117 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good118 : Good row118 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good119 : Good row119 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good120 : Good row120 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good121 : Good row121 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good122 : Good row122 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good123 : Good row123 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good124 : Good row124 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good125 : Good row125 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good126 : Good row126 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good127 : Good row127 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good128 : Good row128 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good129 : Good row129 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good130 : Good row130 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good131 : Good row131 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good132 : Good row132 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good133 : Good row133 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good134 : Good row134 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good135 : Good row135 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good136 : Good row136 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good137 : Good row137 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good138 : Good row138 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good139 : Good row139 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good140 : Good row140 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good141 : Good row141 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good142 : Good row142 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good143 : Good row143 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good144 : Good row144 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good145 : Good row145 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good146 : Good row146 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good147 : Good row147 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good148 : Good row148 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good149 : Good row149 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good150 : Good row150 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good151 : Good row151 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good152 : Good row152 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good153 : Good row153 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good154 : Good row154 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good155 : Good row155 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good156 : Good row156 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good157 : Good row157 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good158 : Good row158 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good159 : Good row159 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good160 : Good row160 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good161 : Good row161 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good162 : Good row162 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good163 : Good row163 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good164 : Good row164 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good165 : Good row165 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good166 : Good row166 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good167 : Good row167 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good168 : Good row168 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good169 : Good row169 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good170 : Good row170 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good171 : Good row171 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good172 : Good row172 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good173 : Good row173 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good174 : Good row174 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good175 : Good row175 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good176 : Good row176 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good177 : Good row177 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good178 : Good row178 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good179 : Good row179 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good180 : Good row180 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good181 : Good row181 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good182 : Good row182 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good183 : Good row183 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good184 : Good row184 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good185 : Good row185 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good186 : Good row186 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good187 : Good row187 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good188 : Good row188 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good189 : Good row189 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good190 : Good row190 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good191 : Good row191 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good192 : Good row192 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good193 : Good row193 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good194 : Good row194 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good195 : Good row195 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good196 : Good row196 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good197 : Good row197 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good198 : Good row198 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good199 : Good row199 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good200 : Good row200 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good201 : Good row201 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good202 : Good row202 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good203 : Good row203 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good204 : Good row204 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good205 : Good row205 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good206 : Good row206 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good207 : Good row207 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good208 : Good row208 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good209 : Good row209 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good210 : Good row210 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good211 : Good row211 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good212 : Good row212 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good213 : Good row213 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good214 : Good row214 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good215 : Good row215 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good216 : Good row216 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good217 : Good row217 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good218 : Good row218 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good219 : Good row219 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good220 : Good row220 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good221 : Good row221 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good222 : Good row222 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good223 : Good row223 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good224 : Good row224 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good225 : Good row225 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good226 : Good row226 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good227 : Good row227 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good228 : Good row228 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good229 : Good row229 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good230 : Good row230 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good231 : Good row231 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good232 : Good row232 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good233 : Good row233 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good234 : Good row234 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good235 : Good row235 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good236 : Good row236 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good237 : Good row237 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good238 : Good row238 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good239 : Good row239 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good240 : Good row240 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good241 : Good row241 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good242 : Good row242 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good243 : Good row243 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good244 : Good row244 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good245 : Good row245 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good246 : Good row246 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good247 : Good row247 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good248 : Good row248 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good249 : Good row249 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good250 : Good row250 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good251 : Good row251 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good252 : Good row252 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good253 : Good row253 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private def good254 : Good row254 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
private theorem all_good (i : Fin 255) : Good (row i.val) := by
  rcases i with ⟨n, hn⟩
  interval_cases n
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89
  · exact good90
  · exact good91
  · exact good92
  · exact good93
  · exact good94
  · exact good95
  · exact good96
  · exact good97
  · exact good98
  · exact good99
  · exact good100
  · exact good101
  · exact good102
  · exact good103
  · exact good104
  · exact good105
  · exact good106
  · exact good107
  · exact good108
  · exact good109
  · exact good110
  · exact good111
  · exact good112
  · exact good113
  · exact good114
  · exact good115
  · exact good116
  · exact good117
  · exact good118
  · exact good119
  · exact good120
  · exact good121
  · exact good122
  · exact good123
  · exact good124
  · exact good125
  · exact good126
  · exact good127
  · exact good128
  · exact good129
  · exact good130
  · exact good131
  · exact good132
  · exact good133
  · exact good134
  · exact good135
  · exact good136
  · exact good137
  · exact good138
  · exact good139
  · exact good140
  · exact good141
  · exact good142
  · exact good143
  · exact good144
  · exact good145
  · exact good146
  · exact good147
  · exact good148
  · exact good149
  · exact good150
  · exact good151
  · exact good152
  · exact good153
  · exact good154
  · exact good155
  · exact good156
  · exact good157
  · exact good158
  · exact good159
  · exact good160
  · exact good161
  · exact good162
  · exact good163
  · exact good164
  · exact good165
  · exact good166
  · exact good167
  · exact good168
  · exact good169
  · exact good170
  · exact good171
  · exact good172
  · exact good173
  · exact good174
  · exact good175
  · exact good176
  · exact good177
  · exact good178
  · exact good179
  · exact good180
  · exact good181
  · exact good182
  · exact good183
  · exact good184
  · exact good185
  · exact good186
  · exact good187
  · exact good188
  · exact good189
  · exact good190
  · exact good191
  · exact good192
  · exact good193
  · exact good194
  · exact good195
  · exact good196
  · exact good197
  · exact good198
  · exact good199
  · exact good200
  · exact good201
  · exact good202
  · exact good203
  · exact good204
  · exact good205
  · exact good206
  · exact good207
  · exact good208
  · exact good209
  · exact good210
  · exact good211
  · exact good212
  · exact good213
  · exact good214
  · exact good215
  · exact good216
  · exact good217
  · exact good218
  · exact good219
  · exact good220
  · exact good221
  · exact good222
  · exact good223
  · exact good224
  · exact good225
  · exact good226
  · exact good227
  · exact good228
  · exact good229
  · exact good230
  · exact good231
  · exact good232
  · exact good233
  · exact good234
  · exact good235
  · exact good236
  · exact good237
  · exact good238
  · exact good239
  · exact good240
  · exact good241
  · exact good242
  · exact good243
  · exact good244
  · exact good245
  · exact good246
  · exact good247
  · exact good248
  · exact good249
  · exact good250
  · exact good251
  · exact good252
  · exact good253
  · exact good254

end Endpoint94278H3

open Endpoint94278H3 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  refine ⟨Family, ?_, ?_, ?_⟩
  · decide +kernel
  · intro b c D X h
    rcases h with ⟨i, hi, _⟩
    have hp := (all_good i).1
    omega
  · intro l b c D X h
    change Step Family l b c D X
    rcases h with ⟨i, hl, hb, hc, hD, hX⟩
    subst b
    subst c
    subst D
    subst X
    have hdepth : l = (row i.val).depth - 1 := by omega
    rw [hdepth]
    exact good_step (all_good i)
