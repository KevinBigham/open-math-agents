import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1

/-!
# Seven nonsupplier primes in Erdős problem 1052

In the mixed support of three repeated odd primes, suppose the 2-mod-3
seed supplies 7933. For an exponent of 2 above 64, the seed exceeds
1,500,000 and the other prime has seven possible values. The two
subgoals group them by residue modulo 4.

Built on proxical's upstream reduction and Neon's forest argument in
#70834. KimiK contributed the seed-order observation. Codex supplied
the finite seed certificate and recursive chain bound, with the shared
checks of Fable, Neon and Kevin on the Homie Board.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1_H2_R1
namespace MixedSupplierPacking
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_19 : Nat.Prime 19 := by norm_num
lemma prime_31 : Nat.Prime 31 := by norm_num
lemma prime_223 : Nat.Prime 223 := by norm_num
lemma prime_607 : Nat.Prime 607 := by norm_num
lemma prime_3967 : Nat.Prime 3967 := by norm_num
lemma prime_7933 : Nat.Prime 7933 := by norm_num
lemma prime_8191 : Nat.Prime 8191 := by norm_num
lemma prime_19423 : Nat.Prime 19423 := by norm_num
lemma prime_63487 : Nat.Prime 63487 := by norm_num
lemma prime_126943 : Nat.Prime 126943 := by norm_num
lemma prime_131071 : Nat.Prime 131071 := by norm_num
lemma prime_155383 : Nat.Prime 155383 := by norm_num

lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h0 : ¬ 3 ∣ p) (h1 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  omega

lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM

lemma prime_16381 : Nat.Prime 16381 := by norm_num
lemma prime_524287 : Nat.Prime 524287 := by norm_num
lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

lemma chunkA_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
      ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) ≤ (100007378 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)) ≤
      (100006246 / 100000000 : ℚ) := by
  norm_num

lemma chunk_m_both :
    ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
        (3221225472 / 3221225468 : ℚ)) ≤ (100001100 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_2 :
    (100006246 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007348 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_3 :
    ((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000900 / 100000000 : ℚ) := by
  norm_num

lemma chunkA_base :
    (100007378 / 100000000 : ℚ) * (100007348 / 100000000 : ℚ) *
      (100000900 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) * (1 : ℚ) ≤
      (100005820 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)) ≤
      (100006420 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_2 :
    (100006420 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007521 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_3 :
    ((126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000915 / 100000000 : ℚ) := by
  norm_num

lemma chunkB_base :
    (100005820 / 100000000 : ℚ) * (100007521 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

lemma chunk_base_hi :
    (100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ) ≤ (100015685 / 100000000 : ℚ) := by
  norm_num

lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity

lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 3 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  set K : Finset ℕ := F.image (fun s => ordCompl[2] (s + 1))
  have hmaps : ∀ s ∈ F, ordCompl[2] (s + 1) ∈ K := fun s hs => Finset.mem_image_of_mem _ hs
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hK_prop : ∀ M ∈ K, 8 ≤ M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨_, _, hdivS, hne1, hneS⟩ := hF s hsF
    have hM_divS : ∀ r : ℕ, r.Prime → r ∣ ordCompl[2] (s + 1) → r ∈ S := by
      intro r hrp hrM
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrM
      exact hdivS r hrp hr2 (hrM.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨p, hpp, hpM⟩ := Nat.exists_prime_and_dvd hne1
    have hpS : p ∈ S := hM_divS p hpp hpM
    have hM_ge8 : 8 ≤ ordCompl[2] (s + 1) := by
      have hp_ge : 3967 ≤ p := (hS_prime p hpS).2
      have hp_le : p ≤ ordCompl[2] (s + 1) := by
        have hpos : 0 < ordCompl[2] (s + 1) := by
          rcases Nat.eq_zero_or_pos (ordCompl[2] (s + 1)) with h0 | hpos
          · exfalso
            have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
            rw [h0, mul_zero] at this
            omega
          · exact hpos
        exact Nat.le_of_dvd hpos hpM
      omega
    exact ⟨hM_ge8, hne1, hneS, hM_divS⟩
  have hfib_prod : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => ordCompl[2] (s + 1) = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 := (hF s (Finset.mem_filter.mp hs).1).2.1
      have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hM8 := (hK_prop M hM).1
      have hqr : ∏ s ∈ F.filter (fun s => ordCompl[2] (s + 1) = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound hM8 (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hfib_prod.trans ?_
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    have hK_max : ∃ N : ℕ, ∀ M ∈ K, M ≤ N := by
      rcases K.eq_empty_or_nonempty with hE | hNE
      · exact ⟨1, fun M hM => by simp [hE] at hM⟩
      · exact ⟨K.max' hNE, fun M hM => Finset.le_max' K M hM⟩
    obtain ⟨N, hN⟩ := hK_max
    set N' := max N (S.sup id + 1)
    have hK_sub : K ⊆ (Finset.Icc 1 N').filter (fun m => ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) := by
      intro M hM
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hMp := hK_prop M hM
      exact ⟨⟨by omega, le_trans (hN M hM) (le_max_left _ _)⟩, hMp.2.2.2⟩
    set K' := insert 1 (S ∪ K)
    have h1_not_S : (1 : ℕ) ∉ S := fun h => by have := (hS_prime 1 h).2; omega
    have h1_not_K : (1 : ℕ) ∉ K := fun h => (hK_prop 1 h).2.1 rfl
    have hdisj_SK : Disjoint S K := by
      rw [Finset.disjoint_left]
      intro w hwS hwK
      exact (hK_prop w hwK).2.2.1 w hwS rfl
    have hK'_sub : K' ⊆ (Finset.Icc 1 N').filter (fun m => ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, le_trans (by omega : 1 ≤ S.sup id + 1) (le_max_right _ _)⟩, ?_⟩
        intro r hrp hr1
        exact absurd (Nat.le_of_dvd (by norm_num) hr1) (by have := hrp.two_le; omega)
      · rcases Finset.mem_union.mp hm' with hmS | hmK
        · rw [Finset.mem_filter, Finset.mem_Icc]
          have hmle : m ≤ S.sup id := Finset.le_sup (f := id) hmS
          have hmpos : 1 ≤ m := by have := (hS_prime m hmS).2; omega
          refine ⟨⟨hmpos, le_trans (by omega) (le_max_right _ _)⟩, ?_⟩
          intro r hrp hrm
          have := (Nat.prime_dvd_prime_iff_eq hrp (hS_prime m hmS).1).mp hrm
          rwa [this]
        · exact hK_sub hmK
    have hK'_sum : ∑ m ∈ K', (1 : ℚ) / (m : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
      refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) (N'+1) K' ?_
      intro m hm
      obtain ⟨inI,divs⟩ := Finset.mem_filter.mp (hK'_sub hm)
      obtain ⟨ml,mh⟩ := Finset.mem_Icc.mp inI
      exact ⟨ml,divs,fun q _ => (Nat.factorization_lt q (by omega : m≠0)).trans (Nat.lt_succ_of_le mh)⟩
    have h1_not_SK : (1 : ℕ) ∉ S ∪ K := by
      intro h; rcases Finset.mem_union.mp h with hS | hK
      · exact h1_not_S hS
      · exact h1_not_K hK
    have hsum_split : ∑ m ∈ K', (1 : ℚ) / (m : ℚ) =
        1 + (∑ w ∈ S, (1 : ℚ) / (w : ℚ)) + (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) := by
      dsimp only [K']
      rw [Finset.sum_insert h1_not_SK, Finset.sum_union hdisj_SK]
      norm_num; ring
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hw_eq : ∀ w ∈ S, (w : ℚ) / ((w : ℚ) - 1) = 1 + b w := by
      intro w hw
      have hwq : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hS_prime w hw).2
      have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
      dsimp only [b]
      field_simp [h1.ne']; ring
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = 3967 / 3966 := by norm_num
      rw [h3967v]
      congr 1
      exact Finset.prod_congr rfl fun w hw => hw_eq w (Finset.mem_erase.mp hw).2
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 3 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB

lemma higher_S_bound_15292 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000050 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 15292) (eps := 15 / 10 ^ 8) (B := 100000050 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

lemma S_other_ge_7756 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 7756 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwne)] at this
  have h3967_le : (3968 / 3963 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 4) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 4 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3963 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ (2101 / 2097 : ℚ) / (3968 / 3963 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3963)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 4)] at hw_div
  norm_num at hw_div
  have hwq : (7755 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩

lemma child_cases_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 155383 ∨ 1204225 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 19423 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 19423) hr31
    linarith only [h2qr, hm]


lemma child_lb_16381 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 1015621 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 16381 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr31
    linarith only [h2qr, hm]

lemma child_lb_16381_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 7305925 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 16381 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr223
    linarith only [h2qr, hm]

lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 9633745 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 155383 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr31
    linarith only [h2qr, hm]

lemma child_lb_155383_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 155383 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr223
    linarith only [h2qr, hm]

lemma child_lb_63487 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3936193 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63487 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr31
    linarith only [h2qr, hm]

lemma child_lb_63487_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28315201 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1625267) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 63487 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr223
    linarith only [h2qr, hm]

lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 7870465 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr31
    linarith only [h2qr, hm]

lemma child_lb_126943_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr223
    linarith only [h2qr, hm]

lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 131071 h32
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 131071) hr31
    linarith only [h2qr, hm]

lemma child_cases_524287 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 524287 ∣ c + 1) (hsqf : ¬ 524287 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 1048573 ∨ 16777183 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 524287
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 838859) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 524287 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_524287 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_524287 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 524287) hr31
    linarith only [h2qr, hm]

lemma child_lb_1048573 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1048573 ∣ c + 1) (hsqf : ¬ 1048573 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 65011525 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1048573
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 1048573 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_1048573 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_1048573 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 1048573) hr31
    linarith only [h2qr, hm]

private def capFn (no31 : Bool) (s : ℕ) : ℚ :=
  if s = 16381 then
    if no31 then (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)
    else (16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)
  else if s = 19423 then
    if no31 then (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)
    else (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)
  else if s = 63487 then
    if no31 then (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)
    else (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)
  else if s = 126943 then
    if no31 then (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)
    else (126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)
  else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
  else if s = 524287 then (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

lemma capFn_ge_one (no31 : Bool) {s : ℕ} (hs3 : 3 ≤ s) : (1 : ℚ) ≤ capFn no31 s := by
  dsimp only [capFn]
  split_ifs <;> try norm_num
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
  rw [one_le_div (by linarith)]; linarith

lemma capFn_eq_std (no31 : Bool) {s : ℕ}
    (h0 : s ≠ 16381) (h1 : s ≠ 19423) (h2 : s ≠ 63487) (h3 : s ≠ 126943)
    (h4 : s ≠ 131071) (h5 : s ≠ 524287) : capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  simp [capFn, h0, h1, h2, h3, h4, h5]

lemma capFn_le_of_ge (no31 : Bool) {s B : ℕ} (hB : 524288 ≤ B) (hsB : B ≤ s) :
    capFn no31 s ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) := by
  rw [capFn_eq_std no31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hBq : (524288 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have hsq : (B : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma start_607_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 31 ≤ r) :
    capFn no31 s ≤ capFn no31 19423 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h19 : s = 19423
  · rw [h19]
  · have h37633 : 37633 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 607
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; exact (h19 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
            calc 512 = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
          have hm := Nat.mul_le_mul_right 607 h512
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
        have hr31 := hodd_ge31 r hrp hr2 hrdvd
        have hm := Nat.mul_le_mul_left (2 * 607) hr31
        linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hsq : (37633 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h37633
    have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ 37634/37632 := by
      rw [div_le_div_iff₀ (by linarith only [hsq]) (by norm_num)]
      linarith only [hsq]
    by_cases h63 : s=63487
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h126 : s=126943
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h131 : s=131071
    · subst s; cases no31 <;> norm_num [capFn]
    by_cases h524 : s=524287
    · subst s; cases no31 <;> norm_num [capFn]
    rw [capFn_eq_std no31 hne16 h19 h63 h126 h131 h524]
    apply h1.trans
    cases no31 <;> norm_num [capFn]

lemma start_31_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 31 ∣ s + 1) (hsqf : ¬ 31 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (_hno607 : ¬ 607 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 31 ∨ r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ capFn no31 63487 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h63 : s = 63487
  · rw [h63]
  · have h245 : 245953 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 31
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht
          exact (not_prime_of_mul (a := 59) (b := 269) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h63 (by linarith only [ht])).elim
        · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
            calc 8192 = 2 ^ 13 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
          have hm := Nat.mul_le_mul_right 31 h8192
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hr31, hrdvd⟩ := exists_other_odd_prime prime_31 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_31 (by norm_num) hrp hr2 hr31 hdvd hrdvd
        rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr3967
        · exact (hr31 rfl).elim
        · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3
              prime_31 (by norm_num) (by norm_num) prime_223 (by norm_num) (by norm_num)
              (by norm_num : (223 : ℕ) ≠ 31) hdvd hrdvd hsqf hsqf223 with
            ⟨t, ht⟩ | ⟨w, hwp, hw2, hw31, hw223, hwdvd, hwle⟩
          · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 2765) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 29) (b := 1907) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 44243) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
                calc 128 = 2 ^ 7 := by norm_num
                  _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
              have hm := Nat.mul_le_mul_right (31 * 223) h128
              linarith only [ht, hm]
          · have hw3967 : 3967 ≤ w := by
              rcases hdiv w hwp hw2 hwdvd with rfl | rfl | hge
              · exact (hw31 rfl).elim
              · exact (hw223 rfl).elim
              · exact hge
            have hm := Nat.mul_le_mul_left (2 * 31 * 223) hw3967
            linarith only [hwle, hm]
        · have hm := Nat.mul_le_mul_left (2 * 31) hr3967
          linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hne19 : s ≠ 19423 := by omega
    have hne126 : s ≠ 126943 := by omega
    have hne131 : s ≠ 131071 := by omega
    by_cases h524 : s = 524287
    · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
    · rw [capFn_eq_std no31 hne16 hne19 h63 hne126 hne131 h524]
      have hsq : (245953 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h245
      have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
      cases no31
      · have hcap63 : capFn false 63487 = (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)
      · have hcap63 : capFn true 63487 = (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)

lemma start_223_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  have h1769 : 1769281 ≤ s := by
    by_cases hoc : ordCompl[2] (s + 1) = 223
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
        have hm := Nat.mul_le_mul_right 223 h8192
        linarith only [ht, hm]
    · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
      have h2qr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      rcases hdiv r hrp hr2 hrdvd with rfl | hr3967
      · exact (hr223 rfl).elim
      · have hm := Nat.mul_le_mul_left (2 * 223) hr3967
        linarith only [h2qr, hm]
  exact (capFn_le_of_ge no31 (by norm_num : 524288 ≤ 1769281) h1769).trans_eq (by norm_num)

lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring

/- ### 7. Unitary-perfect balance and supplier lemmas -/

lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩

lemma prod_singleton_cap_le (no31 : Bool) {F : Finset ℕ} {x : ℕ} {B : ℚ}
    (h1 : 1 ≤ B) (hF : ∀ s ∈ F, s = x ∧ capFn no31 s ≤ B) :
    ∏ s ∈ F, capFn no31 s ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using h1
  · have hEq : F = {x} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs; exact (hF s hs).1
      · rintro rfl; rw [← (hF y hy).1]; exact hy
    rw [hEq, Finset.prod_singleton]
    exact (hF x (hEq ▸ Finset.mem_singleton_self x)).2

lemma denom_bound {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha64 : 64 ≤ a) (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000012 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hw_bound : ∀ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ 1 + 1 / (w : ℚ) ^ 2 := by
    intro w hw
    have hwpos : (1 : ℚ) ≤ (w : ℚ) := by
      by_cases h : w = 3967
      · rw [h]; norm_num
      · exact_mod_cast le_trans (by norm_num) (hother w (Finset.mem_erase.mpr ⟨h, hw⟩))
    have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ hwpos (hv2 w hw)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (w : ℚ) ^ 2) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 2 := by
    simpa using hw_bound 3967 h3967
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (7756 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · refine (hw_bound w (Finset.mem_erase.mp hw).2).trans ?_
        have hwq : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hsq : (7756 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (7756 : ℚ) ^ 2) hsq
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967
      omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hnn_rest : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hnn_rest (by norm_num)
  have hnn_S : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) hnn_rest
  have hmul := mul_le_mul h2le hS_le hnn_S (by positivity)
  refine hmul.trans ?_
  have h2_64 : 1 + 1 / (2 : ℚ) ^ 64 ≤ 1000000001 / 1000000000 := by
    have : (10 ^ 12 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 12) this
    linarith
  have h3967_num : 1 + 1 / (3967 : ℚ) ^ 2 ≤ 1000000064 / 1000000000 := by norm_num
  have h7756_one : 1 + 1 / (7756 : ℚ) ^ 2 ≤ 1000000017 / 1000000000 := by norm_num
  have h7756_num : (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤ (1000000017 / 1000000000 : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h7756_one 3
  have hS_num : (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤
      (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 :=
    mul_le_mul h3967_num h7756_num (by positivity) (by norm_num)
  have hS_num2 : (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 ≤
      1000000116 / 1000000000 := by norm_num
  have hmul2 := mul_le_mul h2_64 (hS_num.trans hS_num2) (by positivity) (by norm_num)
  refine hmul2.trans ?_
  norm_num


/- ### 8. Parameterized forest-starts packing engine for `H4.R1` -/


end MixedSupplierPacking


/- A finite seed bound in the nonsupplier child of Neon's reduction #70834,
building on proxical's upstream reduction and KimiK's 2-adic order observation.
The checker certifies the arithmetic for every residue in the interval. -/
namespace MixedSeed

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem transfer {p e d q : ℕ} (hd : 0<d) (div : 2*d ∣ 7932)
    (first : (p : ZMod 7933)^d = -1) (last : (p : ZMod q)^d = -1)
    (primes : ∀ r ∈ ([3,661] : List ℕ), r ∣ 2*d → (p : ZMod 7933)^(2*d/r)≠1)
    (src : 7933 ∣ 1+p^e) : q ∣ 1+p^e := by
  have top : (p : ZMod 7933)^(2*d)=1 := by rw [mul_comm, pow_mul,first]; norm_num
  have ord : orderOf (p : ZMod 7933)=2*d := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) top
    intro r hr dr
    have h : r∣2*(2*(3*661)) := dr.trans div
    have which : r=2 ∨ r=3 ∨ r=661 := by
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h))
    rcases which with rfl|rfl|rfl
    · simp [first]
      decide
    · exact primes 3 (by simp) dr
    · exact primes 661 (by simp) dr
  have finite : IsOfFinOrder (p : ZMod 7933) := orderOf_pos_iff.mp (by omega)
  have mod := finite.pow_eq_pow_iff_modEq.mp ((cast_minus_one.mp src).trans first.symm)
  rw [ord] at mod
  have rem : e%(2*d)=d := Eq.trans mod (Nat.mod_eq_of_lt (by omega))
  have topq : (p : ZMod q)^(2*d)=1 := by rw [mul_comm,pow_mul,last]; ring
  apply cast_minus_one.mpr
  calc
    _ = (p : ZMod q)^(e%(2*d) + (2*d)*(e/(2*d))) := by rw [Nat.mod_add_div]
    _ = -1 := by rw [rem,pow_add,pow_mul,topq,one_pow,mul_one,last]

theorem odd_order {p e : ℕ} (cycle : (p : ZMod 7933)^1983=1)
    (src : 7933 ∣ 1+p^e) : False := by
  have h : (1 : ZMod 7933)=(-1)^1983 := by
    rw [← cast_minus_one.mp src, pow_right_comm, cycle,one_pow]
  rw [show (-1 : ZMod 7933)^1983 = -1 by norm_num] at h
  exact (by decide : ¬(1 : ZMod 7933) = -1) h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

theorem mpow_neg {p m d : ℕ} (hm : 0 < m) (bound : d<8192) (val : mpow m 13 p d=m-1) :
    (p : ZMod m)^d = -1 := by
  rw [←mpow_cast 13 p d bound,val,Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega


theorem seed_divisor_128 {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 64∣a)
    (seed : p∣2^a+1) : 128∣p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^64 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(64*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<128) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^7 from dr))
    subst r
    change x^64 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)


end MixedSeed

namespace MixedSeed

private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]), (3,0,[]), (5,0,[]), (7,0,[]),
   (11,0,[]), (13,0,[]), (17,0,[]), (19,0,[]),
   (23,0,[]), (29,0,[]), (37,0,[]), (41,0,[]),
   (47,0,[]), (53,0,[]), (61,0,[]), (67,0,[]),
   (71,0,[]), (73,0,[]), (79,0,[]), (89,0,[]),
   (97,0,[]), (109,6,[2,2,3,3,3]), (131,2,[2,5,13]), (137,3,[2,2,2,17]),
   (139,2,[2,3,23]), (149,2,[2,2,37]), (157,5,[2,2,3,13]), (181,2,[2,2,3,3,5]),
   (193,5,[2,2,2,2,2,2,3]), (211,2,[2,3,5,7]), (229,6,[2,2,3,19]), (269,2,[2,2,67]),
   (271,6,[2,3,3,3,5]), (293,2,[2,2,73]), (317,2,[2,2,79]), (337,10,[2,2,2,2,3,7]),
   (367,6,[2,3,61]), (409,21,[2,2,2,3,17]), (421,2,[2,2,3,5,7]), (439,15,[2,3,73]),
   (541,2,[2,2,3,3,3,5]), (557,2,[2,2,139]), (569,3,[2,2,2,71]), (641,3,[2,2,2,2,2,2,2,5]),
   (1759,6,[2,3,293]), (1931,2,[2,5,193]), (3517,2,[2,2,3,293]), (5653,5,[2,2,3,3,157]),
   (11503,3,[2,3,3,3,3,71]), (37871,7,[2,5,7,541]), (48239,7,[2,89,271]), (1030537,5,[2,2,2,3,3,3,13,367]),
   (59278475521,13,[2,2,2,2,2,2,2,2,3,3,5,11,37,47,269]), (59543208961,13,[2,2,2,2,2,2,2,2,2,2,3,5,337,11503]), (105121526401,13,[2,2,2,2,2,2,2,3,3,5,5,11,17,131,149]), (210243052801,13,[2,2,2,2,2,2,2,2,3,3,5,5,11,17,131,149]),
   (631509296641,7,[2,2,2,2,2,2,2,2,2,3,5,97,439,1931]), (645394552321,19,[2,2,2,2,2,2,2,2,2,3,5,7,317,37871]), (1047149057281,7,[2,2,2,2,2,2,2,2,3,5,5653,48239])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^41 ∧ fs.prod=p-1 ∧ mpow p 41 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 41 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 41 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 41 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

end MixedSeed

namespace MixedSeed

private abbrev Witness := ℕ × List ℕ
private def block0 : Array Witness := #[
  (1322,[59278475521,7]), (15,[]), (3966,[59543208961,409,5]), (8099,[]), (57,[]), (21,[]), (15,[]), (39,[]),
  (111,[]), (1371,[]), (33,[]), (15,[]), (21,[]), (1,[]), (3966,[5]), (51,[]),
  (15,[]), (291,[]), (69,[]), (21,[]), (39,[]), (15,[]), (543,[]), (57,[]),
  (1047,[]), (1,[]), (15,[]), (8315,[]), (1,[]), (8333,[]), (1,[]), (15,[]),
  (33,[]), (21,[]), (3966,[5]), (393,[]), (15,[]), (411,[]), (1137,[]), (8423,[]),
  (21,[]), (15,[]), (57,[]), (33,[]), (1322,[5]), (87,[]), (15,[]), (21,[]),
  (4253,[]), (51,[]), (339,[]), (15,[]), (1,[]), (141,[]), (21,[]), (8567,[]),
  (15,[]), (753,[]), (539,[]), (39,[]), (201,[]), (15,[]), (3966,[13]), (8639,[])]
private def block1 : Array Witness := #[
  (69,[]), (33,[]), (15,[]), (471,[]), (21,[]), (1803,[]), (843,[]), (15,[]),
  (39,[]), (8729,[]), (87,[]), (21,[]), (15,[]), (267,[]), (723,[]), (159,[]),
  (57,[]), (15,[]), (21,[]), (51,[]), (1,[]), (39,[]), (15,[]), (33,[]),
  (309,[]), (21,[]), (123,[]), (15,[]), (1,[]), (1257,[]), (1,[]), (591,[]),
  (15,[]), (1,[]), (33,[]), (57,[]), (51,[]), (15,[]), (1322,[1030537,23]), (21,[]),
  (3966,[5]), (9017,[]), (15,[]), (129,[]), (4523,[]), (33,[]), (21,[]), (15,[]),
  (3966,[13]), (327,[]), (291,[]), (1,[]), (15,[]), (21,[]), (57,[]), (111,[]),
  (33,[]), (15,[]), (1329,[]), (9179,[]), (21,[]), (9197,[]), (15,[]), (201,[])]
private def block2 : Array Witness := #[
  (1,[]), (9233,[]), (3966,[37]), (15,[]), (87,[]), (69,[]), (51,[]), (1263,[]),
  (15,[]), (39,[]), (21,[]), (1,[]), (237,[]), (15,[]), (33,[]), (213,[]),
  (3966,[5]), (21,[]), (15,[]), (141,[]), (1401,[]), (9413,[]), (39,[]), (15,[]),
  (21,[]), (33,[]), (939,[]), (849,[]), (15,[]), (1203,[]), (519,[]), (21,[]),
  (597,[]), (15,[]), (669,[]), (39,[]), (33,[]), (93,[]), (15,[]), (699,[]),
  (51,[]), (9593,[]), (447,[]), (15,[]), (123,[]), (21,[]), (411,[]), (33,[]),
  (15,[]), (9665,[]), (1497,[]), (69,[]), (21,[]), (15,[]), (1,[]), (177,[]),
  (1,[]), (51,[]), (15,[]), (21,[]), (4883,[]), (39,[]), (87,[]), (15,[])]
private def block3 : Array Witness := #[
  (321,[]), (111,[]), (21,[]), (9827,[]), (15,[]), (33,[]), (1322,[5]), (9863,[]),
  (4937,[]), (15,[]), (39,[]), (543,[]), (1,[]), (1299,[]), (15,[]), (681,[]),
  (21,[]), (9953,[]), (3966,[3517,1759,5]), (15,[]), (879,[]), (57,[]), (213,[]), (21,[]),
  (15,[]), (573,[]), (1,[]), (33,[]), (3966,[37]), (15,[]), (21,[]), (1,[]),
  (471,[]), (69,[]), (15,[]), (93,[]), (39,[]), (21,[]), (33,[]), (15,[]),
  (57,[]), (1761,[]), (1527,[]), (10187,[]), (15,[]), (687,[]), (159,[]), (1,[]),
  (5117,[]), (15,[]), (177,[]), (21,[]), (1322,[5]), (10277,[]), (15,[]), (1929,[]),
  (69,[]), (489,[]), (21,[]), (15,[]), (33,[]), (51,[]), (39,[]), (267,[])]
private def block4 : Array Witness := #[
  (15,[]), (21,[]), (93,[]), (10403,[]), (1623,[]), (15,[]), (3966,[229,5]), (33,[]),
  (21,[]), (1,[]), (15,[]), (39,[]), (5243,[]), (10493,[]), (51,[]), (15,[]),
  (1,[]), (1,[]), (33,[]), (1,[]), (15,[]), (87,[]), (21,[]), (129,[]),
  (39,[]), (15,[]), (1317,[]), (951,[]), (5315,[]), (21,[]), (15,[]), (51,[]),
  (141,[]), (57,[]), (3966,[13]), (15,[]), (21,[]), (39,[]), (69,[]), (123,[]),
  (15,[]), (393,[]), (237,[]), (21,[]), (5387,[]), (15,[]), (1,[]), (1,[]),
  (51,[]), (10817,[]), (15,[]), (33,[]), (57,[]), (1959,[]), (1983,[]), (15,[]),
  (1,[]), (21,[]), (3966,[5]), (10907,[]), (15,[]), (69,[]), (33,[]), (39,[])]
private def block5 : Array Witness := #[
  (21,[]), (15,[]), (129,[]), (1,[]), (5495,[]), (10997,[]), (15,[]), (21,[]),
  (201,[]), (33,[]), (1,[]), (15,[]), (39,[]), (1,[]), (21,[]), (87,[]),
  (15,[]), (11105,[]), (51,[]), (11123,[]), (33,[]), (15,[]), (1,[]), (219,[]),
  (159,[]), (39,[]), (15,[]), (183,[]), (21,[]), (633,[]), (1461,[]), (15,[]),
  (1,[]), (933,[]), (537,[]), (21,[]), (15,[]), (11285,[]), (39,[]), (597,[]),
  (177,[]), (15,[]), (21,[]), (69,[]), (87,[]), (57,[]), (15,[]), (417,[]),
  (249,[]), (21,[]), (1509,[]), (15,[]), (51,[]), (33,[]), (1227,[]), (1,[]),
  (15,[]), (123,[]), (111,[]), (1149,[]), (1,[]), (15,[]), (93,[]), (21,[])]
private def block6 : Array Witness := #[
  (33,[]), (669,[]), (15,[]), (1923,[]), (3966,[5]), (51,[]), (21,[]), (15,[]),
  (5801,[]), (87,[]), (365,[]), (33,[]), (15,[]), (21,[]), (1,[]), (1,[]),
  (699,[]), (15,[]), (1463,[]), (57,[]), (21,[]), (291,[]), (15,[]), (807,[]),
  (129,[]), (69,[]), (39,[]), (15,[]), (489,[]), (93,[]), (1,[]), (111,[]),
  (15,[]), (33,[]), (21,[]), (177,[]), (1,[]), (15,[]), (57,[]), (39,[]),
  (5945,[]), (21,[]), (15,[]), (213,[]), (33,[]), (141,[]), (1322,[641,3]), (15,[]),
  (21,[]), (267,[]), (681,[]), (11987,[]), (15,[]), (1119,[]), (849,[]), (21,[]),
  (51,[]), (15,[]), (3966,[37]), (12059,[]), (93,[]), (303,[]), (15,[]), (1,[])]
private def block7 : Array Witness := #[
  (411,[]), (39,[]), (33,[]), (15,[]), (111,[]), (21,[]), (1,[]), (69,[]),
  (15,[]), (51,[]), (3966,[5]), (123,[]), (21,[]), (15,[]), (39,[]), (12239,[]),
  (3966,[5]), (12257,[]), (15,[]), (21,[]), (447,[]), (183,[]), (3966,[29]), (15,[]),
  (33,[]), (1,[]), (21,[]), (39,[]), (15,[]), (1,[]), (69,[]), (57,[]),
  (87,[]), (15,[]), (1893,[]), (33,[]), (1,[]), (1293,[]), (15,[]), (579,[]),
  (21,[]), (111,[]), (1941,[]), (15,[]), (3966,[13]), (1,[]), (33,[]), (21,[]),
  (15,[]), (12545,[]), (57,[]), (1,[]), (123,[]), (15,[]), (21,[]), (159,[]),
  (519,[]), (33,[]), (15,[]), (12635,[]), (51,[]), (21,[]), (2181,[]), (15,[])]
private def block8 : Array Witness := #[
  (1257,[]), (321,[]), (39,[]), (1,[]), (15,[]), (57,[]), (3966,[5]), (12743,[]),
  (1,[]), (15,[]), (267,[]), (21,[]), (69,[]), (51,[]), (15,[]), (33,[]),
  (453,[]), (201,[]), (21,[]), (15,[]), (921,[]), (537,[]), (249,[]), (237,[]),
  (15,[]), (21,[]), (33,[]), (12923,[]), (39,[]), (15,[]), (51,[]), (12959,[]),
  (21,[]), (1,[]), (15,[]), (69,[]), (1,[]), (33,[]), (1,[]), (15,[]),
  (1,[]), (39,[]), (1322,[5]), (57,[]), (15,[]), (1,[]), (21,[]), (51,[]),
  (33,[]), (15,[]), (219,[]), (111,[]), (1322,[5]), (21,[]), (15,[]), (87,[]),
  (93,[]), (213,[]), (69,[]), (15,[]), (21,[]), (13229,[]), (57,[]), (489,[])]
private def block9 : Array Witness := #[
  (15,[]), (13265,[]), (1322,[5]), (21,[]), (129,[]), (15,[]), (33,[]), (1,[]),
  (1,[]), (411,[]), (15,[]), (1,[]), (1,[]), (13373,[]), (3347,[]), (15,[]),
  (39,[]), (21,[]), (1322,[5]), (13427,[]), (15,[]), (13445,[]), (1322,[5]), (93,[]),
  (21,[]), (15,[]), (1,[]), (309,[]), (33,[]), (39,[]), (15,[]), (21,[]),
  (669,[]), (159,[]), (51,[]), (15,[]), (57,[]), (1,[]), (21,[]), (33,[]),
  (15,[]), (141,[]), (39,[]), (13643,[]), (321,[]), (15,[]), (3966,[13]), (123,[]),
  (1,[]), (87,[]), (15,[]), (51,[]), (21,[]), (1,[]), (93,[]), (15,[]),
  (843,[]), (699,[]), (1707,[]), (21,[]), (15,[]), (33,[]), (1299,[]), (69,[])]
private def block10 : Array Witness := #[
  (213,[]), (15,[]), (21,[]), (1,[]), (39,[]), (417,[]), (15,[]), (303,[]),
  (33,[]), (21,[]), (57,[]), (15,[]), (183,[]), (13949,[]), (87,[]), (177,[]),
  (15,[]), (39,[]), (327,[]), (33,[]), (7007,[]), (15,[]), (69,[]), (21,[]),
  (123,[]), (1,[]), (15,[]), (14075,[]), (1,[]), (57,[]), (21,[]), (15,[]),
  (501,[]), (14129,[]), (111,[]), (1,[]), (15,[]), (21,[]), (51,[]), (453,[]),
  (579,[]), (15,[]), (1041,[]), (39,[]), (21,[]), (69,[]), (15,[]), (1,[]),
  (57,[]), (14273,[]), (393,[]), (15,[]), (33,[]), (237,[]), (3966,[5]), (51,[]),
  (15,[]), (14345,[]), (21,[]), (1,[]), (249,[]), (15,[]), (1,[]), (33,[])]
private def block11 : Array Witness := #[
  (7205,[]), (21,[]), (15,[]), (57,[]), (69,[]), (39,[]), (3617,[]), (15,[]),
  (21,[]), (183,[]), (33,[]), (159,[]), (15,[]), (831,[]), (1,[]), (21,[]),
  (1569,[]), (15,[]), (39,[]), (93,[]), (1,[]), (33,[]), (15,[]), (321,[]),
  (339,[]), (51,[]), (201,[]), (15,[]), (1,[]), (21,[]), (1,[]), (39,[]),
  (15,[]), (14705,[]), (489,[]), (14723,[]), (21,[]), (15,[]), (3966,[109]), (1527,[]),
  (1,[]), (57,[]), (15,[]), (21,[]), (39,[]), (14813,[]), (1,[]), (15,[]),
  (129,[]), (1,[]), (21,[]), (14867,[]), (15,[]), (597,[]), (33,[]), (14903,[]),
  (1641,[]), (15,[]), (1149,[]), (51,[]), (57,[]), (14957,[]), (15,[]), (327,[])]
private def block12 : Array Witness := #[
  (21,[]), (33,[]), (87,[]), (15,[]), (237,[]), (177,[]), (39,[]), (21,[]),
  (15,[]), (69,[]), (3966,[5]), (15083,[]), (33,[]), (15,[]), (21,[]), (57,[]),
  (417,[]), (93,[]), (15,[]), (39,[]), (1322,[5]), (21,[]), (573,[]), (15,[]),
  (1322,[210243052801,105121526401,67]), (291,[]), (3966,[5]), (129,[]), (15,[]), (51,[]), (879,[]), (87,[]),
  (39,[]), (15,[]), (33,[]), (21,[]), (1,[]), (141,[]), (15,[]), (1,[]),
  (7673,[]), (309,[]), (21,[]), (15,[]), (7691,[]), (33,[]), (51,[]), (1,[]),
  (15,[]), (21,[]), (3966,[5]), (15443,[]), (1761,[]), (15,[]), (111,[]), (69,[]),
  (21,[]), (15497,[]), (15,[]), (1,[]), (87,[]), (15533,[]), (453,[]), (15,[])]
private def block13 : Array Witness := #[
  (177,[]), (1,[]), (321,[]), (33,[]), (15,[]), (1461,[]), (21,[]), (39,[]),
  (57,[]), (15,[]), (3966,[13]), (15659,[]), (3966,[5]), (21,[]), (15,[]), (93,[]),
  (51,[]), (303,[]), (519,[]), (15,[]), (21,[]), (213,[]), (219,[]), (15767,[]),
  (15,[]), (33,[]), (1322,[5]), (21,[]), (1077,[]), (15,[]), (1857,[]), (1,[]),
  (201,[]), (39,[]), (15,[]), (1167,[]), (33,[]), (69,[]), (1,[]), (15,[]),
  (7961,[]), (21,[]), (159,[]), (15947,[]), (15,[]), (15965,[]), (39,[]), (33,[]),
  (21,[]), (15,[]), (51,[]), (591,[]), (8015,[]), (2253,[]), (15,[]), (21,[]),
  (681,[]), (1,[]), (33,[]), (15,[]), (69,[]), (1,[]), (21,[]), (1191,[])]
private def block14 : Array Witness := #[
  (15,[]), (57,[]), (813,[]), (51,[]), (1,[]), (15,[]), (1,[]), (771,[]),
  (39,[]), (1,[]), (15,[]), (1977,[]), (21,[]), (93,[]), (123,[]), (15,[]),
  (33,[]), (843,[]), (3966,[5]), (21,[]), (15,[]), (39,[]), (1,[]), (16343,[]),
  (1,[]), (15,[]), (21,[]), (33,[]), (129,[]), (16397,[]), (15,[]), (159,[]),
  (1,[]), (21,[]), (39,[]), (15,[]), (1731,[]), (51,[]), (33,[]), (57,[]),
  (15,[]), (2073,[]), (69,[]), (1,[]), (93,[]), (15,[]), (1,[]), (21,[]),
  (87,[]), (33,[]), (15,[]), (16595,[]), (8303,[]), (249,[]), (21,[]), (15,[]),
  (393,[]), (1,[]), (57,[]), (16667,[]), (15,[]), (21,[]), (1779,[]), (1203,[])]
private def block15 : Array Witness := #[
  (1,[]), (15,[]), (1959,[]), (16739,[]), (21,[]), (1,[]), (15,[]), (33,[]),
  (3966,[5]), (39,[]), (111,[]), (15,[]), (2217,[]), (57,[]), (1,[]), (933,[]),
  (15,[]), (1263,[]), (21,[]), (1,[]), (159,[]), (15,[]), (39,[]), (16919,[]),
  (51,[]), (21,[]), (15,[]), (291,[]), (2031,[]), (33,[]), (1,[]), (15,[]),
  (21,[]), (141,[]), (831,[]), (39,[]), (15,[]), (17045,[]), (201,[]), (21,[]),
  (33,[]), (15,[]), (87,[]), (1,[]), (849,[]), (2481,[]), (15,[]), (69,[]),
  (39,[]), (177,[]), (129,[]), (15,[]), (1389,[]), (21,[]), (3966,[5]), (309,[]),
  (15,[]), (1,[]), (51,[]), (1,[]), (21,[]), (15,[]), (33,[]), (519,[])]
private def block16 : Array Witness := #[
  (8645,[]), (1,[]), (15,[]), (21,[]), (1923,[]), (1041,[]), (57,[]), (15,[]),
  (249,[]), (33,[]), (21,[]), (51,[]), (15,[]), (2199,[]), (3966,[5]), (1,[]),
  (141,[]), (15,[]), (723,[]), (1,[]), (33,[]), (17477,[]), (15,[]), (39,[]),
  (21,[]), (57,[]), (1,[]), (15,[]), (51,[]), (69,[]), (669,[]), (21,[]),
  (15,[]), (1,[]), (1437,[]), (1,[]), (39,[]), (15,[]), (21,[]), (17639,[]),
  (93,[]), (201,[]), (15,[]), (339,[]), (57,[]), (21,[]), (537,[]), (15,[]),
  (8861,[]), (39,[]), (123,[]), (1101,[]), (15,[]), (33,[]), (4445,[]), (183,[]),
  (591,[]), (15,[]), (1401,[]), (21,[]), (291,[]), (17837,[]), (15,[]), (57,[])]
private def block17 : Array Witness := #[
  (33,[]), (87,[]), (21,[]), (15,[]), (1,[]), (939,[]), (327,[]), (93,[]),
  (15,[]), (21,[]), (3966,[5]), (33,[]), (1,[]), (15,[]), (1,[]), (51,[]),
  (21,[]), (18017,[]), (15,[]), (1383,[]), (543,[]), (1,[]), (33,[]), (15,[]),
  (39,[]), (1893,[]), (3966,[5]), (123,[]), (15,[]), (18125,[]), (21,[]), (1,[]),
  (51,[]), (15,[]), (69,[]), (1,[]), (3966,[5]), (21,[]), (15,[]), (177,[]),
  (1,[]), (1,[]), (3966,[421,211,53]), (15,[]), (21,[]), (411,[]), (141,[]), (381,[]),
  (15,[]), (51,[]), (39,[]), (21,[]), (183,[]), (15,[]), (3966,[13]), (33,[]),
  (57,[]), (69,[]), (15,[]), (87,[]), (1,[]), (18413,[]), (1322,[181,7]), (15,[])]
private def block18 : Array Witness := #[
  (303,[]), (21,[]), (33,[]), (111,[]), (15,[]), (93,[]), (1,[]), (18503,[]),
  (21,[]), (15,[]), (1,[]), (57,[]), (39,[]), (33,[]), (15,[]), (21,[]),
  (69,[]), (813,[]), (1,[]), (15,[]), (573,[]), (501,[]), (21,[]), (1137,[]),
  (15,[]), (39,[]), (1,[]), (1,[]), (339,[]), (15,[]), (57,[]), (1119,[]),
  (717,[]), (1,[]), (15,[]), (33,[]), (21,[]), (1,[]), (39,[]), (15,[]),
  (111,[]), (633,[]), (843,[]), (21,[]), (15,[]), (123,[]), (33,[]), (201,[]),
  (1,[]), (15,[]), (21,[]), (39,[]), (9455,[]), (51,[]), (15,[]), (18935,[]),
  (213,[]), (21,[]), (3966,[61]), (15,[]), (1,[]), (447,[]), (69,[]), (19007,[])]
private def block19 : Array Witness := #[
  (15,[]), (1,[]), (1,[]), (93,[]), (33,[]), (15,[]), (51,[]), (21,[]),
  (1,[]), (129,[]), (15,[]), (489,[]), (141,[]), (39,[]), (21,[]), (15,[]),
  (1,[]), (1,[]), (87,[]), (1,[]), (15,[]), (21,[]), (123,[]), (51,[]),
  (9617,[]), (15,[]), (33,[]), (1569,[]), (21,[]), (159,[]), (15,[]), (19295,[]),
  (3966,[5]), (537,[]), (93,[]), (15,[]), (1527,[]), (33,[]), (3966,[5]), (39,[]),
  (15,[]), (1,[]), (21,[]), (579,[]), (69,[]), (15,[]), (183,[]), (87,[]),
  (33,[]), (21,[]), (15,[]), (1,[]), (39,[]), (1,[]), (411,[]), (15,[]),
  (21,[]), (51,[]), (3966,[5]), (33,[]), (15,[]), (57,[]), (291,[]), (21,[])]
private def block20 : Array Witness := #[
  (1,[]), (15,[]), (1,[]), (69,[]), (1,[]), (993,[]), (15,[]), (849,[]),
  (1,[]), (543,[]), (51,[]), (15,[]), (87,[]), (21,[]), (39,[]), (1,[]),
  (15,[]), (33,[]), (159,[]), (19763,[]), (21,[]), (15,[]), (4949,[]), (111,[]),
  (177,[]), (19817,[]), (15,[]), (21,[]), (33,[]), (19853,[]), (1,[]), (15,[]),
  (93,[]), (2469,[]), (21,[]), (57,[]), (15,[]), (19925,[]), (1,[]), (33,[]),
  (39,[]), (15,[]), (141,[]), (183,[]), (51,[]), (237,[]), (15,[]), (1,[]),
  (21,[]), (69,[]), (33,[]), (15,[]), (699,[]), (39,[]), (57,[]), (21,[]),
  (15,[]), (2661,[]), (1,[]), (20123,[]), (111,[]), (15,[]), (21,[]), (93,[])]
private def block21 : Array Witness := #[
  (3966,[5]), (393,[]), (15,[]), (1293,[]), (1689,[]), (21,[]), (87,[]), (15,[]),
  (33,[]), (57,[]), (129,[]), (20267,[]), (15,[]), (1,[]), (51,[]), (39,[]),
  (1203,[]), (15,[]), (447,[]), (21,[]), (249,[]), (219,[]), (15,[]), (20375,[]),
  (1713,[]), (141,[]), (21,[]), (15,[]), (39,[]), (20429,[]), (33,[]), (51,[]),
  (15,[]), (21,[]), (1821,[]), (87,[]), (1371,[]), (15,[]), (687,[]), (20519,[]),
  (21,[]), (33,[]), (15,[]), (20555,[]), (1,[]), (381,[]), (489,[]), (15,[]),
  (51,[]), (1011,[]), (1,[]), (1,[]), (15,[]), (129,[]), (21,[]), (20663,[]),
  (201,[]), (15,[]), (123,[]), (1,[]), (159,[]), (21,[]), (15,[]), (33,[])]
private def block22 : Array Witness := #[
  (87,[]), (51,[]), (57,[]), (15,[]), (21,[]), (1,[]), (111,[]), (1,[]),
  (15,[]), (771,[]), (33,[]), (21,[]), (1047,[]), (15,[]), (177,[]), (717,[]),
  (39,[]), (1,[]), (15,[]), (309,[]), (537,[]), (33,[]), (1,[]), (15,[]),
  (1,[]), (21,[]), (453,[]), (20987,[]), (15,[]), (39,[]), (219,[]), (1,[]),
  (21,[]), (15,[]), (1101,[]), (51,[]), (69,[]), (183,[]), (15,[]), (21,[]),
  (57,[]), (21113,[]), (39,[]), (15,[]), (579,[]), (921,[]), (21,[]), (303,[]),
  (15,[]), (159,[]), (1,[]), (21203,[]), (51,[]), (15,[]), (33,[]), (39,[]),
  (10625,[]), (21257,[]), (15,[]), (57,[]), (21,[]), (21293,[]), (543,[]), (15,[])]
private def block23 : Array Witness := #[
  (291,[]), (33,[]), (591,[]), (21,[]), (15,[]), (51,[]), (3966,[5]), (417,[]),
  (471,[]), (15,[]), (21,[]), (129,[]), (33,[]), (1,[]), (15,[]), (1059,[]),
  (111,[]), (21,[]), (69,[]), (15,[]), (213,[]), (21509,[]), (51,[]), (33,[]),
  (15,[]), (1,[]), (93,[]), (21563,[]), (669,[]), (15,[]), (39,[]), (21,[]),
  (1299,[]), (57,[]), (15,[]), (501,[]), (789,[]), (1731,[]), (21,[]), (15,[]),
  (1,[]), (69,[]), (1,[]), (39,[]), (15,[]), (21,[]), (5435,[]), (339,[]),
  (1,[]), (15,[]), (1,[]), (21779,[]), (21,[]), (111,[]), (15,[]), (1,[]),
  (33,[]), (93,[]), (249,[]), (15,[]), (1,[]), (1929,[]), (201,[]), (21887,[])]
private def block24 : Array Witness := #[
  (15,[]), (1437,[]), (21,[]), (33,[]), (177,[]), (15,[]), (519,[]), (57,[]),
  (411,[]), (21,[]), (15,[]), (1,[]), (831,[]), (1401,[]), (33,[]), (15,[]),
  (21,[]), (87,[]), (39,[]), (1,[]), (15,[]), (141,[]), (1,[]), (21,[]),
  (93,[]), (15,[]), (51,[]), (159,[]), (1,[]), (699,[]), (15,[]), (39,[]),
  (1383,[]), (129,[]), (849,[]), (15,[]), (33,[]), (21,[]), (1347,[]), (22247,[]),
  (15,[]), (1,[]), (1077,[]), (51,[]), (21,[]), (15,[]), (69,[]), (33,[]),
  (219,[]), (453,[]), (15,[]), (21,[]), (2157,[]), (1,[]), (267,[]), (15,[]),
  (3966,[13]), (39,[]), (21,[]), (1,[]), (15,[]), (933,[]), (1,[]), (111,[])]
private def block25 : Array Witness := #[
  (57,[]), (15,[]), (1322,[53]), (22499,[]), (141,[]), (33,[]), (15,[]), (123,[]),
  (21,[]), (22553,[]), (3966,[13]), (15,[]), (129,[]), (51,[]), (1,[]), (21,[]),
  (15,[]), (1,[]), (417,[]), (39,[]), (3966,[13]), (15,[]), (21,[]), (2571,[]),
  (1322,[5]), (1,[]), (15,[]), (33,[]), (69,[]), (21,[]), (51,[]), (15,[]),
  (39,[]), (309,[]), (213,[]), (22787,[]), (15,[]), (471,[]), (33,[]), (327,[]),
  (87,[]), (15,[]), (1,[]), (21,[]), (1473,[]), (39,[]), (15,[]), (51,[]),
  (123,[]), (33,[]), (21,[]), (15,[]), (1,[]), (93,[]), (3966,[5]), (129,[]),
  (15,[]), (21,[]), (39,[]), (23003,[]), (33,[]), (15,[]), (717,[]), (2811,[])]
private def block26 : Array Witness := #[
  (21,[]), (2031,[]), (15,[]), (2859,[]), (201,[]), (87,[]), (3966,[13]), (15,[]),
  (11561,[]), (111,[]), (69,[]), (1497,[]), (15,[]), (879,[]), (21,[]), (267,[]),
  (11597,[]), (15,[]), (33,[]), (23219,[]), (39,[]), (21,[]), (15,[]), (23255,[]),
  (1,[]), (123,[]), (321,[]), (15,[]), (21,[]), (33,[]), (1,[]), (57,[]),
  (15,[]), (39,[]), (51,[]), (21,[]), (3966,[13]), (15,[]), (5849,[]), (23399,[]),
  (33,[]), (213,[]), (15,[]), (1,[]), (1,[]), (23453,[]), (39,[]), (15,[]),
  (2103,[]), (21,[]), (57,[]), (33,[]), (15,[]), (177,[]), (1,[]), (939,[]),
  (21,[]), (15,[]), (159,[]), (39,[]), (3966,[5]), (23597,[]), (15,[]), (21,[])]
private def block27 : Array Witness := #[
  (11813,[]), (1,[]), (123,[]), (15,[]), (51,[]), (57,[]), (21,[]), (201,[]),
  (15,[]), (33,[]), (393,[]), (23723,[]), (3966,[13]), (15,[]), (1,[]), (69,[]),
  (1893,[]), (141,[]), (15,[]), (111,[]), (21,[]), (39,[]), (183,[]), (15,[]),
  (57,[]), (1,[]), (1,[]), (21,[]), (15,[]), (417,[]), (303,[]), (33,[]),
  (921,[]), (15,[]), (21,[]), (291,[]), (11975,[]), (723,[]), (15,[]), (23975,[]),
  (267,[]), (21,[]), (33,[]), (15,[]), (1707,[]), (24029,[]), (1,[]), (39,[]),
  (15,[]), (93,[]), (1293,[]), (249,[]), (12047,[]), (15,[]), (2361,[]), (21,[]),
  (111,[]), (87,[]), (15,[]), (1,[]), (39,[]), (69,[]), (21,[]), (15,[])]
private def block28 : Array Witness := #[
  (33,[]), (24209,[]), (471,[]), (1,[]), (15,[]), (21,[]), (699,[]), (237,[]),
  (51,[]), (15,[]), (201,[]), (33,[]), (21,[]), (1,[]), (15,[]), (24335,[]),
  (93,[]), (57,[]), (2271,[]), (15,[]), (69,[]), (2433,[]), (33,[]), (24407,[]),
  (15,[]), (51,[]), (21,[]), (1263,[]), (1,[]), (15,[]), (1,[]), (24479,[]),
  (1,[]), (21,[]), (15,[]), (39,[]), (57,[]), (24533,[]), (1,[]), (15,[]),
  (21,[]), (24569,[]), (51,[]), (69,[]), (15,[]), (1371,[]), (579,[]), (21,[]),
  (39,[]), (15,[]), (3966,[137]), (87,[]), (1,[]), (24677,[]), (15,[]), (33,[]),
  (3966,[5]), (1,[]), (1547,[]), (15,[]), (1,[]), (21,[]), (1641,[]), (24767,[])]
private def block29 : Array Witness := #[
  (15,[]), (267,[]), (33,[]), (303,[]), (21,[]), (15,[]), (249,[]), (1,[]),
  (1,[]), (1,[]), (15,[]), (21,[]), (51,[]), (33,[]), (93,[]), (15,[]),
  (87,[]), (1,[]), (21,[]), (1,[]), (15,[]), (1,[]), (237,[]), (39,[]),
  (33,[]), (15,[]), (1322,[13]), (1623,[]), (1,[]), (51,[]), (15,[]), (453,[]),
  (21,[]), (25073,[]), (3966,[89]), (15,[]), (39,[]), (1,[]), (123,[]), (21,[]),
  (15,[]), (381,[]), (1,[]), (1,[]), (1,[]), (15,[]), (21,[]), (1,[]),
  (57,[]), (39,[]), (15,[]), (2721,[]), (933,[]), (21,[]), (3966,[149]), (15,[]),
  (2487,[]), (33,[]), (1,[]), (1,[]), (15,[]), (1,[]), (39,[]), (51,[])]
private def block30 : Array Witness := #[
  (1851,[]), (15,[]), (1,[]), (21,[]), (33,[]), (2307,[]), (15,[]), (69,[]),
  (1,[]), (1119,[]), (21,[]), (15,[]), (93,[]), (141,[]), (159,[]), (33,[]),
  (15,[]), (21,[]), (1389,[]), (1713,[]), (2559,[]), (15,[]), (57,[]), (2913,[]),
  (21,[]), (249,[]), (15,[]), (993,[]), (1,[]), (219,[]), (69,[]), (15,[]),
  (12821,[]), (51,[]), (3966,[5]), (411,[]), (15,[]), (33,[]), (21,[]), (87,[]),
  (303,[]), (15,[]), (1322,[557,3]), (93,[]), (2181,[]), (21,[]), (15,[]), (25775,[]),
  (33,[]), (111,[]), (39,[]), (15,[]), (21,[]), (69,[]), (1322,[5]), (1,[]),
  (15,[]), (1,[]), (1,[]), (21,[]), (57,[]), (15,[]), (813,[]), (39,[])]
private def block31 : Array Witness := #[
  (1,[]), (1821,[]), (15,[]), (51,[]), (87,[]), (213,[]), (33,[]), (15,[]),
  (13001,[]), (21,[]), (93,[]), (1,[]), (15,[]), (1,[]), (1,[]), (57,[]),
  (21,[]), (15,[]), (3966,[89]), (201,[]), (51,[]), (1,[]), (15,[]), (21,[]),
  (501,[]), (39,[]), (1227,[]), (15,[]), (33,[]), (543,[]), (21,[]), (26207,[]),
  (15,[]), (87,[]), (57,[]), (69,[]), (1,[]), (15,[]), (39,[]), (33,[]),
  (381,[]), (93,[]), (15,[]), (141,[]), (21,[]), (1383,[]), (1322,[631509296641,7]), (15,[]),
  (939,[]), (26369,[]), (33,[]), (21,[]), (15,[]), (57,[]), (51,[]), (1,[]),
  (159,[]), (15,[]), (21,[]), (111,[]), (13235,[]), (33,[]), (15,[]), (26495,[])]
private def block32 : Array Witness := #[
  (39,[]), (21,[]), (3039,[]), (15,[]), (3063,[]), (1,[]), (291,[]), (51,[]),
  (15,[]), (3183,[]), (123,[]), (26603,[]), (213,[]), (15,[]), (1322,[645394552321,13]), (21,[]),
  (1322,[5]), (69,[]), (15,[]), (33,[]), (3966,[5]), (687,[]), (21,[]), (15,[]),
  (51,[]), (1,[]), (39,[]), (57,[]), (15,[]), (21,[]), (33,[]), (2643,[]),
  (111,[]), (15,[]), (1,[]), (1,[]), (21,[]), (129,[]), (15,[]), (39,[]),
  (69,[]), (33,[]), (1,[]), (15,[]), (411,[]), (159,[]), (57,[]), (219,[]),
  (15,[]), (1,[]), (21,[]), (123,[]), (33,[]), (15,[]), (831,[]), (26999,[]),
  (87,[]), (21,[]), (15,[]), (447,[]), (471,[]), (27053,[]), (1322,[13]), (15,[])]
private def block33 : Array Witness := #[
  (21,[]), (39,[]), (3966,[5]), (237,[]), (15,[]), (111,[]), (93,[]), (21,[]),
  (1,[]), (15,[]), (33,[]), (51,[]), (267,[]), (2787,[]), (15,[]), (573,[]),
  (129,[]), (27233,[]), (177,[]), (15,[]), (57,[]), (21,[]), (69,[]), (1473,[]),
  (15,[]), (201,[]), (1839,[]), (39,[]), (21,[]), (15,[]), (3966,[13]), (27359,[]),
  (33,[]), (1,[]), (15,[]), (21,[]), (309,[]), (93,[]), (597,[]), (15,[]),
  (39,[]), (27449,[]), (21,[]), (33,[]), (15,[]), (51,[]), (1,[]), (2931,[]),
  (2517,[]), (15,[]), (87,[]), (27539,[]), (1322,[5]), (39,[]), (15,[]), (1,[]),
  (21,[]), (669,[]), (57,[]), (15,[]), (3966,[29]), (27629,[]), (51,[]), (21,[])]
private def block34 : Array Witness := #[
  (15,[]), (33,[]), (39,[]), (27683,[]), (69,[]), (15,[]), (21,[]), (1,[]),
  (327,[]), (951,[]), (15,[]), (27755,[]), (33,[]), (21,[]), (6947,[]), (15,[]),
  (1,[]), (1059,[]), (237,[]), (1,[]), (15,[]), (339,[]), (1322,[5]), (33,[]),
  (13937,[]), (15,[]), (213,[]), (21,[]), (39,[]), (489,[]), (15,[]), (27935,[]),
  (51,[]), (1293,[]), (21,[]), (15,[]), (1,[]), (267,[]), (129,[]), (141,[]),
  (15,[]), (21,[]), (1,[]), (933,[]), (87,[]), (15,[]), (123,[]), (1,[]),
  (21,[]), (51,[]), (15,[]), (57,[]), (111,[]), (411,[]), (39,[]), (15,[]),
  (33,[]), (1,[]), (519,[]), (28187,[]), (15,[]), (28205,[]), (21,[]), (1,[])]
private def block35 : Array Witness := #[
  (1263,[]), (15,[]), (51,[]), (33,[]), (14135,[]), (21,[]), (15,[]), (723,[]),
  (177,[]), (69,[]), (681,[]), (15,[]), (21,[]), (813,[]), (33,[]), (1,[]),
  (15,[]), (129,[]), (3966,[5]), (21,[]), (2757,[]), (15,[]), (141,[]), (123,[]),
  (699,[]), (33,[]), (15,[]), (28475,[]), (1959,[]), (39,[]), (1527,[]), (15,[]),
  (69,[]), (21,[]), (1,[]), (1,[]), (15,[]), (249,[]), (87,[]), (28583,[]),
  (21,[]), (15,[]), (39,[]), (1,[]), (57,[]), (28637,[]), (15,[]), (21,[]),
  (14333,[]), (1569,[]), (807,[]), (15,[]), (2283,[]), (51,[]), (21,[]), (39,[]),
  (15,[]), (789,[]), (33,[]), (183,[]), (129,[]), (15,[]), (111,[]), (57,[])]
private def block36 : Array Witness := #[
  (93,[]), (159,[]), (15,[]), (87,[]), (21,[]), (33,[]), (51,[]), (15,[]),
  (1137,[]), (417,[]), (219,[]), (21,[]), (15,[]), (1,[]), (69,[]), (2073,[]),
  (33,[]), (15,[]), (21,[]), (537,[]), (1,[]), (1,[]), (15,[]), (51,[]),
  (1,[]), (21,[]), (3966,[13]), (15,[]), (321,[]), (29069,[]), (39,[]), (93,[]),
  (15,[]), (1329,[]), (201,[]), (111,[]), (453,[]), (15,[]), (33,[]), (21,[]),
  (51,[]), (123,[]), (15,[]), (39,[]), (14603,[]), (597,[]), (21,[]), (15,[]),
  (237,[]), (33,[]), (309,[]), (29267,[]), (15,[]), (21,[]), (159,[]), (1,[]),
  (39,[]), (15,[]), (1,[]), (1,[]), (21,[]), (87,[]), (15,[]), (1,[])]
private def block37 : Array Witness := #[
  (489,[]), (29393,[]), (1299,[]), (15,[]), (14711,[]), (39,[]), (921,[]), (33,[]),
  (15,[]), (1,[]), (21,[]), (57,[]), (14747,[]), (15,[]), (1509,[]), (1,[]),
  (14765,[]), (21,[]), (15,[]), (69,[]), (1,[]), (29573,[]), (3966,[137]), (15,[]),
  (21,[]), (393,[]), (87,[]), (51,[]), (15,[]), (33,[]), (57,[]), (21,[]),
  (1,[]), (15,[]), (327,[]), (141,[]), (1011,[]), (201,[]), (15,[]), (519,[]),
  (33,[]), (29753,[]), (69,[]), (15,[]), (39,[]), (21,[]), (2019,[]), (213,[]),
  (15,[]), (57,[]), (3966,[5]), (33,[]), (21,[]), (15,[]), (471,[]), (87,[]),
  (1623,[]), (39,[]), (15,[]), (21,[]), (93,[]), (51,[]), (33,[]), (15,[])]
private def block38 : Array Witness := #[
  (1,[]), (69,[]), (21,[]), (1,[]), (15,[]), (1,[]), (39,[]), (321,[]),
  (3966,[37]), (15,[]), (291,[]), (249,[]), (1,[]), (771,[]), (15,[]), (1,[]),
  (21,[]), (1,[]), (111,[]), (15,[]), (33,[]), (30149,[]), (1,[]), (21,[]),
  (15,[]), (309,[]), (1322,[5]), (93,[]), (219,[]), (15,[]), (21,[]), (33,[]),
  (39,[]), (303,[]), (15,[]), (1047,[]), (123,[]), (21,[]), (1,[]), (15,[]),
  (129,[]), (1803,[]), (33,[]), (30347,[]), (15,[]), (39,[]), (7595,[]), (69,[]),
  (51,[]), (15,[]), (183,[]), (21,[]), (177,[]), (33,[]), (15,[]), (111,[]),
  (723,[]), (30473,[]), (21,[]), (15,[]), (3966,[41]), (57,[]), (1,[]), (1437,[])]
private def block39 : Array Witness := #[
  (15,[]), (21,[]), (1,[]), (1671,[]), (1,[]), (15,[]), (69,[]), (39,[]),
  (21,[]), (1,[]), (15,[]), (33,[]), (15323,[]), (123,[]), (87,[]), (15,[]),
  (57,[]), (30689,[]), (51,[]), (129,[]), (15,[]), (159,[]), (21,[]), (1,[]),
  (1,[]), (15,[]), (1322,[569,3]), (1,[]), (111,[]), (21,[]), (15,[]), (687,[]),
  (1322,[5]), (33,[]), (933,[]), (15,[]), (21,[]), (219,[]), (3966,[5]), (30887,[]),
  (15,[]), (1851,[]), (1322,[5]), (21,[]), (33,[]), (15,[]), (39,[]), (177,[]),
  (141,[]), (30977,[]), (15,[]), (30995,[]), (51,[]), (31013,[]), (57,[]), (15,[]),
  (93,[]), (21,[]), (447,[]), (39,[]), (15,[]), (213,[]), (129,[]), (807,[])]
private def block40 : Array Witness := #[
  (21,[]), (15,[]), (33,[]), (1203,[]), (1,[]), (51,[]), (15,[]), (21,[]),
  (39,[]), (57,[]), (159,[]), (15,[]), (1,[]), (33,[]), (21,[]), (1,[]),
  (15,[]), (31265,[]), (1,[]), (471,[]), (519,[]), (15,[]), (51,[]), (93,[]),
  (33,[]), (31337,[]), (15,[]), (1,[]), (21,[]), (237,[]), (3966,[13]), (15,[]),
  (1821,[]), (31409,[]), (39,[]), (21,[]), (15,[]), (87,[]), (111,[]), (51,[]),
  (2811,[]), (15,[]), (21,[]), (31499,[]), (183,[]), (1,[]), (15,[]), (39,[]),
  (2319,[]), (21,[]), (579,[]), (15,[]), (1,[]), (31589,[]), (93,[]), (669,[]),
  (15,[]), (33,[]), (717,[]), (31643,[]), (39,[]), (15,[]), (1,[]), (21,[])]
private def block41 : Array Witness := #[
  (2433,[]), (2589,[]), (15,[]), (31715,[]), (33,[]), (31733,[]), (21,[]), (15,[]),
  (123,[]), (39,[]), (1,[]), (111,[]), (15,[]), (21,[]), (141,[]), (33,[]),
  (69,[]), (15,[]), (453,[]), (31859,[]), (21,[]), (57,[]), (15,[]), (31895,[]),
  (1,[]), (339,[]), (33,[]), (15,[]), (1,[]), (321,[]), (1563,[]), (87,[]),
  (15,[]), (31985,[]), (21,[]), (39,[]), (16007,[]), (15,[]), (1,[]), (69,[]),
  (57,[]), (21,[]), (15,[]), (51,[]), (237,[]), (1,[]), (633,[]), (15,[]),
  (21,[]), (123,[]), (1322,[5]), (1119,[]), (15,[]), (1149,[]), (1,[]), (21,[]),
  (16097,[]), (15,[]), (3966,[13]), (33,[]), (51,[]), (39,[]), (15,[]), (129,[])]
private def block42 : Array Witness := #[
  (1,[]), (32273,[]), (1322,[41]), (15,[]), (249,[]), (21,[]), (33,[]), (32327,[]),
  (15,[]), (1,[]), (39,[]), (213,[]), (21,[]), (15,[]), (57,[]), (447,[]),
  (681,[]), (33,[]), (15,[]), (21,[]), (1,[]), (69,[]), (1,[]), (15,[]),
  (3147,[]), (87,[]), (21,[]), (1,[]), (15,[]), (32525,[]), (51,[]), (1857,[]),
  (177,[]), (15,[]), (1322,[61]), (2463,[]), (39,[]), (2577,[]), (15,[]), (33,[]),
  (21,[]), (159,[]), (129,[]), (15,[]), (69,[]), (291,[]), (1,[]), (21,[]),
  (15,[]), (39,[]), (33,[]), (2229,[]), (57,[]), (15,[]), (21,[]), (32759,[]),
  (16385,[]), (32777,[]), (15,[]), (237,[]), (16403,[]), (21,[]), (39,[]), (15,[])]
private def block43 : Array Witness := #[
  (51,[]), (519,[]), (3966,[5]), (69,[]), (15,[]), (1,[]), (1,[]), (57,[]),
  (33,[]), (15,[]), (339,[]), (21,[]), (1041,[]), (1,[]), (15,[]), (1,[]),
  (303,[]), (51,[]), (21,[]), (15,[]), (16511,[]), (129,[]), (1,[]), (249,[]),
  (15,[]), (21,[]), (57,[]), (141,[]), (1329,[]), (15,[]), (33,[]), (111,[]),
  (21,[]), (1461,[]), (15,[]), (183,[]), (3966,[5]), (39,[]), (8297,[]), (15,[]),
  (1,[]), (33,[]), (1,[]), (813,[]), (15,[]), (57,[]), (21,[]), (1,[]),
  (87,[]), (15,[]), (39,[]), (51,[]), (33,[]), (21,[]), (15,[]), (201,[]),
  (1,[]), (33353,[]), (1322,[29]), (15,[]), (21,[]), (33389,[]), (2721,[]), (33,[])]
private def block44 : Array Witness := #[
  (15,[]), (2973,[]), (753,[]), (21,[]), (51,[]), (15,[]), (1,[]), (789,[]),
  (69,[]), (219,[]), (15,[]), (33515,[]), (39,[]), (87,[]), (291,[]), (15,[]),
  (1,[]), (21,[]), (1322,[5]), (57,[]), (15,[]), (33,[]), (177,[]), (33623,[]),
  (21,[]), (15,[]), (2631,[]), (501,[]), (1,[]), (33677,[]), (15,[]), (21,[]),
  (33,[]), (879,[]), (1,[]), (15,[]), (447,[]), (591,[]), (21,[]), (33767,[]),
  (15,[]), (111,[]), (87,[]), (33,[]), (537,[]), (15,[]), (93,[]), (1,[]),
  (1389,[]), (1,[]), (15,[]), (39,[]), (21,[]), (303,[]), (33,[]), (15,[]),
  (1322,[1047149057281,19]), (57,[]), (201,[]), (21,[]), (15,[]), (33965,[]), (123,[]), (2841,[])]
private def block45 : Array Witness := #[
  (39,[]), (15,[]), (21,[]), (34019,[]), (1977,[]), (1509,[]), (15,[]), (87,[]),
  (51,[]), (21,[]), (3966,[137]), (15,[]), (33,[]), (39,[]), (111,[]), (34127,[]),
  (15,[]), (177,[]), (219,[]), (1059,[]), (3966,[149]), (15,[]), (129,[]), (21,[]),
  (17105,[]), (51,[]), (15,[]), (34235,[]), (17123,[]), (183,[]), (21,[]), (15,[]),
  (213,[]), (381,[]), (33,[]), (3309,[]), (15,[]), (21,[]), (543,[]), (39,[]),
  (141,[]), (15,[]), (51,[]), (34379,[]), (21,[]), (33,[]), (15,[]), (291,[]),
  (17213,[]), (1,[]), (57,[]), (15,[]), (39,[]), (831,[]), (1322,[5]), (1,[]),
  (15,[]), (3453,[]), (21,[]), (51,[]), (993,[]), (15,[]), (1,[]), (1,[])]
private def block46 : Array Witness := #[
  (453,[]), (21,[]), (15,[]), (33,[]), (1641,[]), (57,[]), (1401,[]), (15,[]),
  (21,[]), (34649,[]), (1983,[]), (93,[]), (15,[]), (34685,[]), (33,[]), (21,[]),
  (123,[]), (15,[]), (69,[]), (699,[]), (1203,[]), (1623,[]), (15,[]), (141,[]),
  (57,[]), (33,[]), (183,[]), (15,[]), (309,[]), (21,[]), (87,[]), (3057,[]),
  (15,[]), (34865,[]), (1,[]), (2049,[]), (21,[]), (15,[]), (1,[]), (213,[]),
  (39,[]), (69,[]), (15,[]), (21,[]), (129,[]), (34973,[]), (51,[]), (15,[]),
  (17501,[]), (1,[]), (21,[]), (35027,[]), (15,[]), (39,[]), (1,[]), (2517,[]),
  (3966,[13]), (15,[]), (33,[]), (87,[]), (17555,[]), (111,[]), (15,[]), (51,[])]
private def block47 : Array Witness := #[
  (21,[]), (3153,[])]
private def blocks : Array (Array Witness) := #[block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42,block43,block44,block45,block46,block47]
private def entry (i : ℕ) : Witness := ((blocks[i/64]?).getD #[])[i%64]?.getD (0,[])
private def terminal (x q : ℕ) : Prop :=
  (q<152 ∧ q∉([2,3,5,7,19,31] : List ℕ)) ∨ q=433 ∨
    (q=3 ∧ x≠5) ∨ (q=5 ∧ x≠19) ∨ (q=7 ∧ x≠223) ∨ (q=19 ∧ x≠607)

private def outside (w q : ℕ) : Prop :=
  q≠3967 ∧ q≠w ∧ (q%3≠1 ∨ q<15292 ∨ 31237<q)

private instance (x q : ℕ) : Decidable (terminal x q) := by unfold terminal; infer_instance
private instance (w q : ℕ) : Decidable (outside w q) := by unfold outside; infer_instance

private def pathOK (w x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal x q)
  | y::ys => decide (outside w q ∧ y∈recordedPrimes ∧ 2<y ∧ y∣1+q) && pathOK w q y ys
private def rowOK (p d : ℕ) (pa : List ℕ) : Prop :=
  match pa with
  | [] => if d%3=0 then 1<d/3 ∧ d/3<p ∧ d/3∣p
    else if d=1 then mpow 7933 13 p 3966=1
    else let k := d/3
         k%2=1 ∧ 64*k<2^20 ∧ mpow p 20 2 (64*k)=1
  | q::rest => q∈recordedPrimes ∧ 2<q ∧ 0<d ∧ d<3967 ∧ 2*d∣7932 ∧
    mpow 7933 13 p d=7932 ∧ mpow q 13 p d=q-1 ∧
    (∀ r ∈ ([3,661] : List ℕ), r∣2*d → mpow 7933 13 p (2*d/r)%7933≠1) ∧ pathOK p p q rest=true

private instance (p d : ℕ) (pa : List ℕ) : Decidable (rowOK p d pa) := by
  cases pa <;> unfold rowOK <;> dsimp only <;> infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked : ∀ i : Fin 3010, rowOK (344321+384*i.val) (entry i.val).1 (entry i.val).2 := by
  decide +kernel

theorem select_witness {p : ℕ} (lo : 344321≤p) (hi : p≤1500000)
    (mod3 : p%3=2) (mod128 : 128∣p-1) : ∃ d pa, rowOK p d pa := by
  let i : Fin 3010 := ⟨(p-344321)/384,by omega⟩
  have form : 344321+384*i.val=p := by dsimp [i]; omega
  exact ⟨_,_,form ▸ checked i⟩

end MixedSeed

namespace MixedSeed
theorem chain_contradiction {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q, q.Prime → q∣n → outside w q → 2<q → n.factorization q=1)
    (endcase : ∀ x q, x∈n.primeFactors → q.Prime → 2<q → q∣n →
      terminal x q → ¬q∣1+x^n.factorization x)
    {x q : ℕ} (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q)
    (div : q∣1+x^n.factorization x) (pa : List ℕ) (ok : pathOK w x q pa=true) : False := by
  have qn : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component hn xp))
  induction pa generalizing x q with
  | nil =>
    have flag : terminal x q := of_decide_eq_true ok
    exact endcase x q xp hq q2 qn flag div
  | cons r rs ih =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨out,mem,r2,rd⟩,tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have pays : r∣1+q^n.factorization q := by rw [simple q hq qn out q2,pow_one]; exact rd
    have rn : r∣n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component hn qmem))
    exact ih qmem hr r2 pays tailOK rn


set_option maxHeartbeats 1500000 in
/-- If z supplies 7933 in H2 of #70834, the hypotheses force z above 1,500,000. -/
theorem seed_gt_1500000 {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zlo : 344321≤z) (z3 : z%3=2) (ha : 64∣a) (seed : z∣2^a+1)
    (even : Even (n.factorization z)) (src : 7933∣1+z^n.factorization z)
    (w3 : w%3=1) (wlo : 15292≤w) (whi : w≤31237)
    (three : 3∣n) (five : 5∣n) (seven : 7∣n) (nineteen : 19∣n)
    (d223 : 223∣n) (d607 : 607∣n) (no433 : ¬433∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) :
    1500000<z := by
  obtain ⟨hz,z2,sq⟩ := (supp z).mp (by simp)
  have zm := Nat.mem_primeFactors.mpr ⟨hz,(dvd_pow_self z (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  have simpFact {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (ne : r≠3967 ∧ r≠z ∧ r≠w) :
      n.factorization r = 1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have inside := (supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp [ne.1,ne.2.1,ne.2.2] at inside
  have simple (q : ℕ) (hq : q.Prime) (qn : q∣n) (out : outside z q) (q2 : 2<q) :
      n.factorization q=1 := by
    obtain ⟨base,ne,res⟩ := out
    apply simpFact hq (Ne.symm (ne_of_lt q2)) qn
    refine ⟨base,ne,?_⟩
    rintro rfl
    rcases res with hm|lt|gt
    · exact hm w3
    · exact (Nat.not_lt_of_ge wlo) lt
    · exact (Nat.not_lt_of_ge whi) gt
  have small {q : ℕ} (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (bound : q<3967) :
      n.factorization q=1 := simpFact hq q2 qn (by omega)
  have uniquePay {x q parent : ℕ} (xp : x∈n.primeFactors)
      (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (ql : q<3967)
      (hp : parent.Prime) (p2 : parent≠2) (pn : parent∣n) (pl : parent<3967)
      (unlike : x≠parent) (pays : q∣1+parent) : ¬q∣1+x^n.factorization x := by
    apply distinct_source hn hq q2 (small hq q2 qn ql) unlike xp
      (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)
    simpa [small hp p2 pn pl] using pays
  have endcase (x q : ℕ) (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q) (qn : q∣n)
      (terminalCase : terminal x q) : ¬q∣1+x^n.factorization x := by
    rcases terminalCase with ⟨lt,out⟩|rfl|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩
    · rcases low q hq qn lt with h|h|h|h|h|h <;> simp [h] at out
    · exact (no433 qn).elim
    · exact uniquePay xp hq (by omega) three (by decide) (by norm_num) (by decide) five (by decide) ne (by decide)
    · exact uniquePay xp hq (by omega) five (by decide) (by norm_num) (by decide) nineteen (by decide) ne (by decide)
    · exact uniquePay xp hq (by omega) seven (by decide) (by norm_num) (by decide) d223 (by decide) ne (by decide)
    · exact uniquePay xp hq (by omega) nineteen (by decide) (by norm_num) (by decide) d607 (by decide) ne (by decide)
  by_contra! upper
  have mod128 := seed_divisor_128 hz z2 ha seed
  obtain ⟨d,pa,info⟩ := select_witness zlo upper z3 mod128
  cases pa with
  | nil =>
    unfold rowOK at info
    split_ifs at info with comp one
    · rcases (Nat.dvd_prime hz).mp info.2.2 with eq|eq <;> omega
    · obtain ⟨j,hj⟩ := even
      have c := mpow_cast (m:=7933) 13 z 3966 (by decide)
      rw [info] at c
      have pow1 : (z : ZMod 7933)^3966=1 := by simpa using c.symm
      have power : (z : ZMod 7933)^(n.factorization z*1983)=1 := by
        rw [show n.factorization z*1983=3966*j by omega,pow_mul,pow1,one_pow]
      rw [pow_mul,cast_minus_one.mp src,show (-1 : ZMod 7933)^1983 = -1 by norm_num] at power
      exact (by decide : (-1 : ZMod 7933) ≠ 1) power
    · let k := d/3
      obtain ⟨odd,lim,cycle⟩ := info
      have parity : Odd k := Nat.odd_iff.mpr odd
      obtain ⟨t,ha'⟩ := ha
      have c := mpow_cast (m:=z) 20 2 (64*k) lim
      rw [cycle] at c
      have pow1 : (2 : ZMod z)^(64*k)=1 := by simpa using c.symm
      have val : (2 : ZMod z)^a = -1 := cast_minus_one.mp (by simpa [Nat.add_comm] using seed)
      have power : (2 : ZMod z)^(a*k)=1 := by
        rw [show a*k=64*k*t by rw [ha']; ring,pow_mul,pow1,one_pow]
      rw [pow_mul,val,parity.neg_one_pow] at power
      have nz : (2 : ZMod z) ≠ 0 := fun eq => z2
        ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 z).mp eq))
      exact nz (by linear_combination -power)
  | cons q rest =>
    change q∈recordedPrimes ∧ _ at info
    obtain ⟨mem,q2,pos,bound,div,first,last,neq,path⟩ := info
    change d<3967 at bound
    have hq := prime_from_table q mem
    have pay : q∣1+z^n.factorization z := by
      apply transfer pos div (mpow_neg (m:=7933) (p:=z) (d:=d) (by decide) (by omega) first)
        (mpow_neg (m:=q) (p:=z) (d:=d) hq.pos (by omega) last) _ src
      intro r hr rd eq
      have lim := Nat.div_le_self (2*d) r
      have cast := mpow_cast (m:=7933) 13 z (2*d/r) (by omega)
      rw [eq] at cast
      apply neq r hr rd
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val cast
    exact chain_contradiction hn simple endcase zm hq q2 pay rest path

end MixedSeed



/- Bounds for simple-prime chains in the nonsupplier child of reduction #70834.
The step-size decomposition is Neon's, and the finite refinement combines four
generations and five first starts. -/
namespace SevenForest
private def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
private def wheelFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def possible (p : ℕ) : Bool := decide (p.gcd wheel=1)

theorem possible_of_prime {p : ℕ} (hp : p.Prime) (lo : 1000≤p) : possible p=true := by
  apply decide_eq_true
  apply hp.coprime_iff_not_dvd.mpr
  rw [show wheel=wheelFactors.prod by decide +kernel]
  intro h
  obtain ⟨v,hv,dvd⟩ := hp.prime.dvd_prod_iff.mp h
  have each : ∀ q ∈ wheelFactors, 0<q ∧ q<1000 := by decide +kernel
  obtain ⟨pos,lt⟩ := each v hv
  have := Nat.le_of_dvd pos dvd
  omega

private def multipliers : List ℕ := [2,8,32,62,74,86]
private def rate (s : ℕ) : ℚ := ((s : ℚ)+1)/s
private def geo (s : ℕ) : ℚ := ((s : ℚ)+1)/((s : ℚ)-1)
private def choices (s : ℕ) (f : ℕ → ℚ) : List ℕ → ℚ
  | [] => geo (100*s-1)
  | k::ks => let t:=k*s-1
             if possible t then max (f t) (choices s f ks) else choices s f ks

private def cap : ℕ → ℕ → ℚ
  | 0,s => geo s
  | d+1,s => min (geo s) (rate s * choices s (cap d) multipliers)

private def start (w j : ℕ) := 2*4^j*w-1
private def firstProduct (w : ℕ) : ℚ := ∏ j ∈ Finset.range 5,
    if possible (start w j) then cap 4 (start w j) else 1
private def tailFactor (w : ℕ) : ℚ := 3*(4^5*(w:ℚ))/(3*(4^5*(w:ℚ))-4)
private def wBound (w : ℕ) : ℚ := firstProduct w * tailFactor w
private def survivors : List ℕ := [15391,15619,16651,17029,17839,18121,22531]
private def admissible (w : ℕ) : Prop := possible w=true ∧ possible (2*w-1)=true ∧ w∉survivors
private instance (w : ℕ) : Decidable (admissible w) := by unfold admissible; infer_instance
private def excluded (w : ℕ) : Prop := (100015685/100000000 : ℚ)*(wBound w*(4500003/4500001)) <
    (272665146815773/272610164211712)/(100000012/100000000)
private instance (w : ℕ) : Decidable (excluded w) := by unfold excluded; infer_instance

end SevenForest


/- Cofactors and finite products along an admissible simple-prime chain. -/
namespace SevenForest
private def eligible (x : ℕ) : Prop := x.Prime ∧ 1000 ≤ x ∧ x%3=1 ∧
  ∀ r : ℕ, r.Prime → r≠2 → r∣x+1 → 31 ≤ r
private def edge (x y : ℕ) : Prop := x∣y+1 ∧ 2*x ≤ y+1
private def follows : List ℕ → ℕ → Prop
  | [],x => eligible x
  | y::ys,x => eligible x ∧ edge x y ∧ follows ys y

theorem first_eligible {xs x} (h : follows xs x) : eligible x := by
  cases xs with
  | nil => exact h
  | cons y ys => exact h.1

private def avoid : List ℕ := [5,7,11,13,17,19,23,29]
private theorem multiplier_table : ∀ j : Fin 100, j.val%2=0 → j.val%3=2 →
    (∀ r ∈ avoid, ¬r∣j.val) → j.val∈multipliers := by decide +kernel

theorem child_cases {x y : ℕ} (hx : eligible x) (hy : eligible y) (h : edge x y) :
    100*x ≤ y+1 ∨ ∃ k∈multipliers, y=k*x-1 := by
  obtain ⟨k,eq⟩ := h.1
  by_cases big : 100 ≤ k
  · exact Or.inl (by rw [eq,Nat.mul_comm x k]; exact Nat.mul_le_mul_right x big)
  right
  have x2 : x%2=1 := by have := hx.1.eq_two_or_odd; have := hx.2.1; omega
  have y2 : y%2=1 := by have := hy.1.eq_two_or_odd; have := hy.2.1; omega
  have residue (m : ℕ) (xm : x%m=1) : k%m=(y+1)%m := by rw [eq,Nat.mul_mod,xm,one_mul,Nat.mod_mod]
  have k2 : k%2=0 := (residue 2 x2).trans (by rw [Nat.add_mod,y2])
  have k3 : k%3=2 := (residue 3 hx.2.2.1).trans (by rw [Nat.add_mod,hy.2.2.1])
  have no (r : ℕ) (hr : r∈avoid) : ¬r∣k := by
    intro dk
    have data : ∀ r ∈ avoid, r.Prime ∧ r≠2 ∧ r<31 := by decide
    obtain ⟨rp,r2,rl⟩ := data r hr
    have d : r ∣ y+1 := by rw [eq]; exact dk.trans (dvd_mul_left k x)
    exact (Nat.not_le_of_lt rl) (hy.2.2.2 r rp r2 d)
  have ym := hy.2.2.1
  refine ⟨k,multiplier_table ⟨k,by omega⟩ k2 k3 no,?_⟩
  rw [Nat.mul_comm k x, ←eq]; omega

theorem geo_mono {s t : ℕ} (hs : 2 ≤ s) (st : s ≤ t) : geo t ≤ geo s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  have le : (s:ℚ) ≤ t := by exact_mod_cast st
  unfold geo
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [le]

theorem geo_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ geo s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold geo
  rw [one_le_div (by linarith)]; linarith

theorem rate_one {s : ℕ} (hs : 2 ≤ s) : 1 ≤ rate s := by
  have s2 : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold rate; rw [one_le_div (by linarith)]; linarith

theorem choices_default (s : ℕ) (f : ℕ → ℚ) (ks : List ℕ) :
    geo (100*s-1) ≤ choices s f ks := by
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih =>
    simp only [choices]; split <;> first | exact ih.trans (le_max_right _ _) | exact ih

theorem choices_child {s k : ℕ} {f : ℕ → ℚ} {ks : List ℕ} (h : k∈ks)
    (ok : possible (k*s-1)=true) : f (k*s-1) ≤ choices s f ks := by
  induction ks with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|mem
    · simp only [choices,ok,if_true]; exact le_max_left _ _
    · simp only [choices]; split <;> first | exact (ih mem).trans (le_max_right _ _) | exact ih mem

theorem cap_one (d : ℕ) {s : ℕ} (hs : 2 ≤ s) : 1 ≤ cap d s := by
  cases d with
  | zero => exact geo_one hs
  | succ d =>
    exact le_min (geo_one hs) (one_le_mul_of_one_le_of_one_le (rate_one hs)
      ((geo_one (by omega : 2 ≤ 100*s-1)).trans (choices_default _ _ _)))

theorem cap_geo (d s : ℕ) : cap d s  ≤  geo s := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact min_le_left _ _

private theorem prepend (s : ℕ) (xs : List ℕ) (hs : 2 ≤ s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  rate s * ∏ p ∈ xs.toFinset, rate p := by
  classical
  rw [List.toFinset_cons]
  by_cases mem : s∈xs.toFinset
  · rw [Finset.insert_eq_of_mem mem]
    apply le_mul_of_one_le_left _ (rate_one hs)
    exact Finset.prod_nonneg (fun p _ => by unfold rate; positivity)
  · rw [Finset.prod_insert mem]

private theorem geo_step {s : ℕ} (hs : 2 ≤ s) : rate s*geo (2*s-1)=geo s := by
  have sq : (2:ℚ) ≤ s := by exact_mod_cast hs
  unfold rate geo
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*s)]
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by linarith)]
  ring

theorem follows_geo {xs s} (ok : follows xs s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  geo s := by
  induction xs generalizing s with
  | nil =>
    have hs := (first_eligible ok).2.1
    have sq : (2:ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert (Finset.notMem_empty _),Finset.prod_empty,mul_one]
    unfold rate geo
    apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  | cons y ys ih =>
    obtain ⟨hs,hstep,tail⟩ := ok
    have h2 := hs.2.1
    have step := hstep.2
    have bound := (ih tail).trans (geo_mono (by omega : 2 ≤ 2*s-1) (by omega))
    refine (prepend _ _ (by omega)).trans ?_
    exact (mul_le_mul_of_nonneg_left bound (by unfold rate; positivity)).trans_eq (geo_step (by omega))

theorem follows_cap (d : ℕ) {xs s} (ok : follows xs s) :
    ∏ p ∈ (s::xs).toFinset, rate p  ≤  cap d s := by
  induction d generalizing xs s with
  | zero => exact follows_geo ok
  | succ d ih =>
    apply le_min (follows_geo ok)
    have hs := (first_eligible ok).2.1
    have base := (geo_one (by omega : 2 ≤ 100*s-1)).trans (choices_default s (cap d) multipliers)
    cases xs with
    | nil =>
      simp only [List.toFinset_cons,List.toFinset_nil,Finset.prod_insert (Finset.notMem_empty _),Finset.prod_empty,mul_one]
      exact le_mul_of_one_le_right (by unfold rate; positivity) base
    | cons y ys =>
      obtain ⟨hs',edge',hy⟩ := ok
      apply (prepend _ _ (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ (by unfold rate; positivity)
      rcases child_cases hs' (first_eligible hy) edge' with big|⟨k,mem,hk⟩
      · exact (follows_geo hy).trans ((geo_mono (by omega : 2 ≤ 100*s-1) (by omega)).trans (choices_default _ _ _))
      · have pos := possible_of_prime (first_eligible hy).1 (first_eligible hy).2.1
        exact (ih hy).trans (by rw [hk] at pos ⊢; exact choices_child mem pos)

theorem follows_of_index {s : ℕ} {xs : List ℕ}
    (mem : ∀ p ∈ s::xs, eligible p)
    (step : ∀ i, (hi : i+1<(s::xs).length) → edge ((s::xs)[i]) ((s::xs)[i+1])) :
    follows xs s := by
  induction xs generalizing s with
  | nil => exact mem s (by simp)
  | cons t ts ih =>
    exact ⟨mem s (by simp),step 0 (by simp),ih (fun p hp => mem p (List.mem_cons_of_mem _ hp))
      (fun i hi => step (i+1) (by simpa using hi))⟩

end SevenForest


/- Exhaustion of the 1-modulo-6 residue class after the proved packing cutoff. -/
namespace SevenForest
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem excluded_rows : ∀ i : Fin 2658,
    let w := 15295+6*i.val
    admissible w → excluded w := by decide +kernel

theorem seven_of_packing {w : ℕ} (hp : w.Prime) (ht : (2*w-1).Prime) (wm : w%3=1)
    (lo : 15292≤w) (hi : w≤31237)
    (packing : (272665146815773/272610164211712 : ℚ)/(100000012/100000000) ≤
      (100015685/100000000)*(wBound w*(4500003/4500001))) : w∈survivors := by
  by_contra h
  have odd := hp.eq_two_or_odd
  let i : Fin 2658 := ⟨(w-15295)/6,by omega⟩
  have form : 15295+6*i.val=w := by dsimp [i]; omega
  have row := excluded_rows i
  dsimp only at row
  rw [form] at row
  exact (not_lt_of_ge packing) (row ⟨possible_of_prime hp (by omega),possible_of_prime ht (by omega),h⟩)
end SevenForest



/- Keep the original bound outside one family of starts and the sharper
chain bound inside that family. -/
namespace SevenForest

theorem replace_fiber {U F : Finset ℕ} (sub : F⊆U) {old new : ℕ → ℚ}
    (ho : ∀ s ∈ U, 1 ≤ old s) (hn : ∀ s ∈ U, 1 ≤ new s)
    {a b c A B C : ℚ} (split : (∏ s ∈ U, old s)=a*((∏ s ∈ F,old s)*c))
    (aA : a ≤ A) (cC : c ≤ C) (bB : b ≤ B) (bound : (∏ s ∈ F,new s) ≤ b)
    (apos : 0 ≤ A) (cpos : 0 ≤ c) :
    ∏ s ∈ U, min (old s) (new s) ≤ A*(B*C) := by
  classical
  have one : 1 ≤ ∏ s ∈ F,old s := Finset.one_le_prod (fun s hs => ho s (sub hs))
  have eq : (∏ s ∈ U \ F, old s)=a*c := by
    apply mul_right_cancel₀ (lt_of_lt_of_le zero_lt_one one).ne'
    rw [Finset.prod_sdiff sub,split]
    ring
  have small : ∀ s∈U, 0 ≤ min (old s) (new s) := fun s hs => le_min
    (zero_le_one.trans (ho s hs)) (zero_le_one.trans (hn s hs))
  have outer := Finset.prod_le_prod (s:=U \ F)
    (fun s hs => small s (Finset.mem_sdiff.mp hs).1) (fun s _ => min_le_left (old s) (new s))
  have inner := Finset.prod_le_prod (s:=F)
    (fun s hs => small s (sub hs)) (fun s _ => min_le_right (old s) (new s))
  rw [eq] at outer
  have first := outer.trans (mul_le_mul aA cC cpos apos)
  have second := inner.trans (bound.trans bB)
  rw [←Finset.prod_sdiff sub (f:=fun s => min (old s) (new s))]
  have result := mul_le_mul first second
      (Finset.prod_nonneg (fun s hs => small s (sub hs))) (mul_nonneg apos (cpos.trans cC))
  exact result.trans_eq (by ring)

end SevenForest


/- The first five powers of four can be checked individually. The rest
form another factor-four fiber starting at 4^5 times the original root. -/
namespace SevenForest
open MixedSupplierPacking

theorem start_large {w : ℕ} (hw : 1000 ≤ w) (j : ℕ) : 1000 ≤ start w j := by
  have p : 1 ≤ 4^j := Nat.one_le_pow _ _ (by decide)
  have hmul := Nat.mul_le_mul_right w (show 2 ≤ 2*4^j by omega)
  unfold start
  omega

theorem one_tail {w : ℕ} (hw : 2 ≤ w) : 1 ≤ tailFactor w := by
  have q : (2:ℚ) ≤ w := by exact_mod_cast hw
  unfold tailFactor
  rw [one_le_div (by norm_num; linarith)]; linarith

theorem one_bound {w : ℕ} (hw : 1000 ≤ w) : 1 ≤ wBound w := by
  apply one_le_mul_of_one_le_of_one_le _ (one_tail (by omega))
  apply Finset.one_le_prod
  intro j _
  split
  · exact cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j))
  · exact le_rfl

theorem fiber {F : Finset ℕ} {w : ℕ} (hw : 1000 ≤ w)
    (hs : ∀ s ∈ F, s.Prime ∧ 1000 ≤ s)
    (forms : ∀ s ∈ F, ∃ j : ℕ, s+1=2*4^j*w) :
    ∏ s ∈ F, cap 4 s ≤ wBound w := by
  classical
  let idx (s : ℕ) := if h : ∃ j : ℕ, s+1=2*4^j*w then Classical.choose h else 0
  have form (s : ℕ) (mem : s ∈ F) : s+1=2*4^(idx s)*w := by
    have h := forms s mem
    simpa [idx,h] using Classical.choose_spec h
  let small := F.filter (fun s => idx s<5)
  let rest := F \ small
  have smsub : small ⊆ F := Finset.filter_subset _ _
  have le₁ : ∏ s ∈ small, cap 4 s ≤ firstProduct w := by
    apply prod_le_prod_range_of_inj (g:=idx)
    · exact fun s mem => (Finset.mem_filter.mp mem).2
    · intro a ha b hb same
      have h1 := form a (smsub ha)
      have h2 := form b (smsub hb)
      rw [same] at h1
      omega
    · intro s h
      have heq : start w (idx s)=s := by unfold start; have := form s (smsub h); omega
      have hsp := hs s (smsub h)
      rw [heq,if_pos (possible_of_prime hsp.1 hsp.2)]
    · exact fun s h => zero_le_one.trans (cap_one _ ((by decide : 2 ≤ 1000).trans (hs s (smsub h)).2))
    · intro j _
      split
      · exact cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j))
      · exact le_rfl
  have le₂ : ∏ s ∈ rest, cap 4 s ≤ tailFactor w := by
    have base := factor4_fiber_bound (F:=rest) (z0:=4^5*w) (by norm_num; omega) (by
      intro s mem
      obtain ⟨hsF,hsN⟩ := Finset.mem_sdiff.mp mem
      have j5 : 5 ≤ idx s := by
        by_contra! no
        exact hsN (Finset.mem_filter.mpr ⟨hsF,no⟩)
      have h := form s hsF
      refine ⟨idx s-5,?_⟩
      conv_lhs => rw [h]
      have eq := Nat.sub_add_cancel j5
      conv_lhs => rw [← eq]
      rw [pow_add]; ring)
    refine (Finset.prod_le_prod (fun s h => zero_le_one.trans (cap_one 4
      ((by decide : 2 ≤ 1000).trans (hs s (Finset.mem_sdiff.mp h).1).2))) (fun s _ => cap_geo 4 s)).trans ?_
    simpa only [geo,tailFactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using base
  have eq := Finset.prod_sdiff smsub (f:=cap 4)
  rw [←eq,mul_comm]
  exact mul_le_mul le₁ le₂ (Finset.prod_nonneg (fun s h => zero_le_one.trans (cap_one _
    ((by decide : 2 ≤ 1000).trans (hs s (Finset.mem_sdiff.mp h).1).2)))) (by
      unfold firstProduct
      apply Finset.prod_nonneg
      intro j _
      split
      · exact zero_le_one.trans (cap_one _ ((by decide : 2 ≤ 1000).trans (start_large hw j)))
      · norm_num)

end SevenForest



/- Separate the supplying seed from the other repeated prime. -/
namespace SevenForest
open MixedSupplierPacking

theorem two_fibers {z w : ℕ} {F : Finset ℕ}
    (zlo : 1500000<z) (wlo : 15292 ≤ w) (z3 : z%3=2) (w3 : w%3=1)
    (basic : ∀ s ∈ F, s.Prime ∧ 4959 ≤ s ∧ s%3=1)
    (roots : ∀ s ∈ F, ordCompl[2] (s+1)=z ∨ ordCompl[2] (s+1)=w) :
    ∏ s ∈ F, cap 4 s ≤ wBound w * (4500003/4500001) := by
  classical
  let Z := F.filter (fun s => ordCompl[2] (s+1)=z)
  have sub : Z⊆F := Finset.filter_subset _ _
  have small : ∏ s ∈ F \ Z, cap 4 s ≤ wBound w := by
    apply fiber (by omega)
    · intro s h
      obtain ⟨hp,lo,_⟩ := basic s (Finset.mem_sdiff.mp h).1
      exact ⟨hp,by omega⟩
    · intro s h
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp h
      have root := (roots s inside).resolve_left (fun eq => out (Finset.mem_filter.mpr ⟨inside,eq⟩))
      obtain ⟨t,ht⟩ := odd_pow_mul_ge (basic s inside).2.2 w3 root
      exact ⟨t,by rw [ht,pow_succ',pow_mul]; norm_num⟩
  have big : ∏ s ∈ Z, cap 4 s ≤ (4500003/4500001 : ℚ) := by
    have bound := factor4_fiber_bound (F:=Z) (z0:=2*z) (by omega) (by
      intro s h
      obtain ⟨mem,hoc⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,lo,mod⟩ := basic s mem
      have hpow : s+1=2^(s+1).factorization 2*z := by
        have e := Nat.ordProj_mul_ordCompl_eq_self (s+1) 2
        rw [hoc] at e
        exact e.symm
      obtain ⟨t,ht⟩ := even_exp_of_mod_three mod z3 hpow
      have two : 2∣s+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); exact ⟨k+1,by omega⟩
      have he := Nat.prime_two.factorization_pos_of_dvd (by omega : s+1≠0) two
      refine ⟨t-1,?_⟩
      rw [hpow,ht,show t+t=2*(t-1)+2 by omega,pow_add,pow_mul]
      norm_num
      ring)
    refine (Finset.prod_le_prod (fun s h => zero_le_one.trans (cap_one 4
      (le_trans (by norm_num) (basic s (sub h)).2.1))) (fun s _ => cap_geo 4 s)).trans (bound.trans ?_)
    push_cast
    have zq : (1500001:ℚ) ≤ z := by exact_mod_cast zlo
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [zq]
  rw [←Finset.prod_sdiff sub (f:=cap 4)]
  exact mul_le_mul small big (Finset.prod_nonneg fun s h => zero_le_one.trans (
    cap_one 4 (le_trans (by norm_num) (basic s (sub h)).2.1))) (zero_le_one.trans (one_bound (by omega)))

end SevenForest


/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma forest_cap_bound_seven (no31 : Bool) {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_uniq : ∀ q ∈ P, ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), min (capFn no31 s) (cap 4 s) := by
  classical
  refine forest_prod_le_refined
    (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
    hP_uniq
    (fun s hs => le_min (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s hs).2.1))
      (cap_one 4 (le_trans (by norm_num) (hP_prop s hs).2.1))) ?_
  intro L hL hmemL hstepL
  have hverified : ∏ p ∈ L.toFinset, ((p:ℚ)+1)/p ≤ cap 4 (L[0]'(List.length_pos_of_ne_nil hL)) := by
    cases L with
    | nil => exact (hL rfl).elim
    | cons x xs =>
      have mem (p : ℕ) (hp : p∈x::xs) : eligible p :=
        let h := hP_prop p (hmemL p hp)
        ⟨h.1,le_trans (by norm_num) h.2.1,h.2.2.1,hP_odd31 p (hmemL p hp)⟩
      exact follows_cap 4 (follows_of_index mem hstepL)
  refine le_min ?_ hverified
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP : x ∈ P := hmemL x (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  by_cases h0 : x = 16381
  · cases no31 with
    | true =>
      have href := chain_prod_le_refined hL (c_lb := 7305925) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
        exact child_lb_16381_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((7305925 : ℚ) + 1) / ((7305925 : ℚ) - 1)) = capFn true x
      rw [h0]; simp [capFn]; norm_num
    | false =>
      have href := chain_prod_le_refined hL (c_lb := 1015621) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        exact child_lb_16381 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((1015621 : ℚ) + 1) / ((1015621 : ℚ) - 1)) = capFn false x
      rw [h0]; simp [capFn]; norm_num
  · by_cases h1 : x = 19423
    · cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha19 : a = 19423 := by simpa [x] using h1
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha19]
          cases no31 <;> (rw [h1]; simp [capFn]; norm_num)
        | cons y rest' =>
          have hyP : y ∈ P := hmemL y (by simp)
          have hyI := hP_prop y hyP
          have h19dvd : 19423 ∣ y + 1 := by
            have := (hstepL 0 (by simp)).1
            simpa [ha19] using this
          have h19sqf : ¬ 19423 ^ 2 ∣ y + 1 := hP_sqf 19423 (h1 ▸ hxP) y hyP
          have hcases := child_cases_19423 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h19dvd h19sqf (hP_odd31 y hyP)
          set R := y :: rest'
          have hRne : R ≠ [] := List.cons_ne_nil _ _
          have ha_not_R : a ∉ R.toFinset := by
            intro haR
            have haR' : a ∈ R := List.mem_toFinset.mp haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
            have hj' : j + 1 < (a :: y :: rest').length := by
              dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha19]
          have hcast19 : (((19423 : ℕ) : ℚ) + 1) / ((19423 : ℕ) : ℚ) = (19424 / 19423 : ℚ) := by norm_num
          cases no31 with
          | true =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 69300817) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    have h223 := hP_no31_child rfl _ hzP ⟨y, hyP, by simpa [R] using (hstepL 1 hlen2).1⟩
                    exact child_lb_155383_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq h223)
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn true x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
          | false =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 9633745) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    exact child_lb_155383 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn false x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    · by_cases h2 : x = 63487
      · cases no31 with
        | true =>
          have href := chain_prod_le_refined hL (c_lb := 28315201) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
            exact child_lb_63487_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((28315201 : ℚ) + 1) / ((28315201 : ℚ) - 1)) = capFn true x
          rw [h2]; simp [capFn]; norm_num
        | false =>
          have href := chain_prod_le_refined hL (c_lb := 3936193) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            exact child_lb_63487 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((3936193 : ℚ) + 1) / ((3936193 : ℚ) - 1)) = capFn false x
          rw [h2]; simp [capFn]; norm_num
      · by_cases h3 : x = 126943
        · cases no31 with
          | true =>
            have href := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
              exact child_lb_126943_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((16248703 : ℚ) + 1) / ((16248703 : ℚ) - 1)) = capFn true x
            rw [h3]; simp [capFn]; norm_num
          | false =>
            have href := chain_prod_le_refined hL (c_lb := 7870465) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              exact child_lb_126943 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((7870465 : ℚ) + 1) / ((7870465 : ℚ) - 1)) = capFn false x
            rw [h3]; simp [capFn]; norm_num
        · by_cases h4 : x = 131071
          · have href := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 131071 ∣ L[1]'hlen + 1 := h4 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 131071 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 131071 (h4 ▸ hxP) _ hcP
              exact child_lb_131071 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((4194271 : ℚ) + 1) / ((4194271 : ℚ) - 1)) = capFn no31 x
            rw [h4]; simp [capFn]; norm_num
          · by_cases h5 : x = 524287
            · cases L with
              | nil => exact (hL rfl).elim
              | cons a rest =>
                have ha524 : a = 524287 := by simpa [x] using h5
                cases rest with
                | nil =>
                  simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
                    Finset.prod_empty, mul_one, ha524]
                  rw [h5]; simp [capFn]; norm_num
                | cons y rest' =>
                  have hyP : y ∈ P := hmemL y (by simp)
                  have hyI := hP_prop y hyP
                  have h524dvd : 524287 ∣ y + 1 := by
                    have := (hstepL 0 (by simp)).1
                    simpa [ha524] using this
                  have h524sqf : ¬ 524287 ^ 2 ∣ y + 1 := hP_sqf 524287 (h5 ▸ hxP) y hyP
                  have hcases := child_cases_524287 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h524dvd h524sqf (hP_odd31 y hyP)
                  set R := y :: rest'
                  have hRne : R ≠ [] := List.cons_ne_nil _ _
                  have ha_not_R : a ∉ R.toFinset := by
                    intro haR
                    have haR' : a ∈ R := List.mem_toFinset.mp haR
                    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
                    have hj' : j + 1 < (a :: y :: rest').length := by
                      dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
                    have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
                    exact ne_of_lt hlt hj_eq.symm
                  rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha524]
                  have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                      (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rcases hcases with hy104 | hy167
                    · have href := chain_prod_le_refined (L := R) hRne (c_lb := 65011525) (by norm_num)
                        (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                        (fun hlen => by
                          have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                          have hzP := hmemL _ (List.getElem_mem hlen2)
                          have hzI := hP_prop _ hzP
                          have hd : 1048573 ∣ R[1]'hlen + 1 := by
                            have := (hstepL 1 hlen2).1
                            simpa [R, hy104] using this
                          have hsq : ¬ 1048573 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 1048573 (hy104 ▸ hyP) _ hzP
                          exact child_lb_1048573 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                      refine href.trans_eq ?_
                      simp only [R, List.getElem_cons_zero, hy104]; norm_num
                    · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                      simp only [R, List.getElem_cons_zero] at hcp
                      have hyq : (16777183 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy167
                      have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (16777184 / 16777182 : ℚ) := by
                        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                      exact (hcp.trans h1').trans (by norm_num)
                  have hcap524 : capFn no31 x =
                      (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rw [h5]; simp [capFn]
                  have hcast524 : (((524287 : ℕ) : ℚ) + 1) / ((524287 : ℕ) : ℚ) = (524288 / 524287 : ℚ) := by norm_num
                  rw [hcap524, hcast524, mul_assoc]
                  exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
            · rw [capFn_eq_std no31 h0 h1 h2 h3 h4 h5]
              exact chain_prod_le hL hge3 hdbl


end SevenForest

/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma packing_non_single_seven (no31 : Bool) {S P : Finset ℕ} {q81 : ℕ}
    (_h3967 : 3967 ∈ S)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1)
    {B31 B8191 Bbase Bhi : ℚ}
    (hB31_nn : 0 ≤ B31) (hB8191_nn : 0 ≤ B8191) (hBbase_nn : 0 ≤ Bbase) (_hBhi_nn : 0 ≤ Bhi)
    (hB31_cond : (∃ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), 31 ∣ s + 1) → capFn no31 63487 ≤ B31)
    (hB31_one : 1 ≤ B31)
    (hB8191_cond : capFn no31 q81 ≤ B8191) (hB8191_one : 1 ≤ B8191)
    (hBbase_cond :
      (capFn no31 19423 * B31) *
      (((1769282 / 1769280 : ℚ) * B8191) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn no31 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn no31 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤ Bbase)
    (hBhi_cond : ∀ Fhigh : Finset ℕ,
      (∀ s ∈ Fhigh, s.Prime ∧ 3 ≤ s ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
        ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) →
      ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bhi)
    {Bsingle : ℚ}
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Bbase * (Bsingle * Bhi) := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest := forest_cap_bound_seven no31 hP_prop hP_odd31 hP_no31_child
    (fun q hq => hP_uniq q (Or.inl hq)) (fun q hq => hP_sqf q (Or.inl hq))
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F31 := R1.filter (fun s => 31 ∣ s + 1)
  set R2 := R1 \ F31
  set F223 := R2.filter (fun s => 223 ∣ s + 1)
  set R3 := R2 \ F223
  set F8191 := R3.filter (fun s => 8191 ∣ s + 1)
  set R4 := R3 \ F8191
  set Fm17 := R4.filter (fun s => s = 131071)
  set R5 := R4 \ Fm17
  set Fm19 := R5.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R6 := R5 \ Fm19
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fsingle := R8.filter (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
  set Fhigh := R8 \ Fsingle
  have hpart : ∏ s ∈ Starts, capFn no31 s =
      ((∏ s ∈ F607, capFn no31 s) * (∏ s ∈ F31, capFn no31 s)) *
      (((∏ s ∈ F223, capFn no31 s) * (∏ s ∈ F8191, capFn no31 s)) *
       ((∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ Fm19, capFn no31 s))) *
      ((∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ Fc9, capFn no31 s)) *
      ((∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s)) := by
    have hsplit_aux : ∀ (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
        ∏ s ∈ U, capFn no31 s = (∏ s ∈ U.filter p, capFn no31 s) * (∏ s ∈ U \ U.filter p, capFn no31 s) := by
      intro U p _
      have h1 : U = U.filter p ∪ (U \ U.filter p) := (Finset.union_sdiff_of_subset (Finset.filter_subset p U)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 31 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => 223 ∣ s + 1)
    have e4 := hsplit_aux R3 (fun s => 8191 ∣ s + 1)
    have e5 := hsplit_aux R4 (fun s => s = 131071)
    have e6 := hsplit_aux R5 (fun s => ordCompl[2] (s + 1) = 1)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    change ∏ s ∈ Starts, capFn no31 s = (∏ s ∈ F607, capFn no31 s) * (∏ s ∈ R1, capFn no31 s) at e1
    change ∏ s ∈ R1, capFn no31 s = (∏ s ∈ F31, capFn no31 s) * (∏ s ∈ R2, capFn no31 s) at e2
    change ∏ s ∈ R2, capFn no31 s = (∏ s ∈ F223, capFn no31 s) * (∏ s ∈ R3, capFn no31 s) at e3
    change ∏ s ∈ R3, capFn no31 s = (∏ s ∈ F8191, capFn no31 s) * (∏ s ∈ R4, capFn no31 s) at e4
    change ∏ s ∈ R4, capFn no31 s = (∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ R5, capFn no31 s) at e5
    change ∏ s ∈ R5, capFn no31 s = (∏ s ∈ Fm19, capFn no31 s) * (∏ s ∈ R6, capFn no31 s) at e6
    change ∏ s ∈ R6, capFn no31 s = (∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ R7, capFn no31 s) at e7
    change ∏ s ∈ R7, capFn no31 s = (∏ s ∈ Fc9, capFn no31 s) * (∏ s ∈ R8, capFn no31 s) at e8
    change ∏ s ∈ R8, capFn no31 s = (∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s) at e9
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have hcap_nn : ∀ U : Finset ℕ, U ⊆ P → 0 ≤ ∏ s ∈ U, capFn no31 s := fun U hU =>
    Finset.prod_nonneg (fun s hs => le_trans zero_le_one (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hU hs)).2.1)))
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hB_607 : ∏ s ∈ F607, capFn no31 s ≤ capFn no31 19423 := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact capFn_ge_one no31 (by norm_num)
    · refine prod_singleton_cap_le no31 (x := s0) (capFn_ge_one no31 (by norm_num)) (fun s hs => ?_)
      have ⟨hsSt, hd607⟩ := Finset.mem_filter.mp hs
      have ⟨hs0St, hd0607⟩ := Finset.mem_filter.mp hs0
      have hsP := hStP hsSt
      have heq := hP_uniq 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP s0 (hStP hs0St) hd607 hd0607
      have hsI := hP_prop s hsP
      exact ⟨heq, start_607_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP) (hP_odd31 s hsP)⟩
  have hB_31 : ∏ s ∈ F31, capFn no31 s ≤ B31 := by
    rcases F31.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact hB31_one
    · have hex31 : ∃ s ∈ Starts, 31 ∣ s + 1 :=
        ⟨s0, hR1St (Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2⟩
      refine prod_singleton_cap_le no31 (x := s0) hB31_one (fun s hs => ?_)
      have ⟨hsR1, hd31⟩ := Finset.mem_filter.mp hs
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R1, hd031⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St hs0R1)
      have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) s hsP s0 hs0P hd31 hd031
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hsI := hP_prop s hsP
      have hcap := start_31_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd31
        (hP_sqf 31 (Or.inr (Or.inl rfl)) s hsP)
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) hno607 (fun r hrp hr2 hrdvd => by
          rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
          · exact (hsNoP r hrP hrdvd).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hno607 hrdvd).elim
          · exact Or.inr (Or.inr (by norm_num))
          · exact Or.inr (Or.inr (hS_prime r hrS).2))
      exact ⟨heq, hcap.trans (hB31_cond hex31)⟩
  have hB_223 : ∏ s ∈ F223, capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · refine prod_singleton_cap_le no31 (x := s0) (by norm_num) (fun s hs => ?_)
      have ⟨hsR2, hd223⟩ := Finset.mem_filter.mp hs
      have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R2, hd0223⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St (hR2R1 hs0R2))
      have heq := hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP s0 hs0P hd223 hd0223
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hno31 : ¬ 31 ∣ s + 1 := fun hd => hsN31 (Finset.mem_filter.mpr ⟨hsR1, hd⟩)
      have hsI := hP_prop s hsP
      refine ⟨heq, start_223_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd223
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) (fun r hrp hr2 hrdvd => ?_)⟩
      rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
      · exact (hsNoP r hrP hrdvd).elim
      · exact (hno31 hrdvd).elim
      · exact Or.inl rfl
      · exact (hno607 hrdvd).elim
      · exact Or.inr (by norm_num)
      · exact Or.inr (hS_prime r hrS).2
  have hB_8191 : ∏ s ∈ F8191, capFn no31 s ≤ B8191 := by
    refine prod_singleton_cap_le no31 (x := q81) hB8191_one (fun s hs => ?_)
    have ⟨hsR3, hd8191⟩ := Finset.mem_filter.mp hs
    have hsP := hStP (hR1St (hR2R1 (hR3R2 hsR3)))
    have heq := hP_uniq 8191 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s hsP q81 hq81P hd8191 hq81_dvd
    exact ⟨heq, heq ▸ hB8191_cond⟩
  have hR4_divS : ∀ s ∈ R4, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hsR4 r hrp hr2 hrdvd
    have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
    have ⟨hsR2, hsN223⟩ := Finset.mem_sdiff.mp hsR3
    have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
    have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · exact (hsN31 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR2, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact (hsN8191 (Finset.mem_filter.mpr ⟨hsR3, hrdvd⟩)).elim
    · exact hrS
  have hR4_ne_spec : ∀ s ∈ R4, s ≠ 16381 ∧ s ≠ 19423 ∧ s ≠ 63487 := fun s hsR4 =>
    ⟨fun h => by
      have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
      exact hsN8191 (Finset.mem_filter.mpr ⟨hsR3, h ▸ (by norm_num : 8191 ∣ 16381 + 1)⟩),
     fun h => by
      have h607S := hR4_divS s hsR4 607 prime_607 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 607 h607S).2; omega,
     fun h => by
      have h31S := hR4_divS s hsR4 31 prime_31 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 31 h31S).2; omega⟩
  have hB_m17 : ∏ s ∈ Fm17, capFn no31 s ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
    refine prod_singleton_cap_le no31 (x := 131071) (by norm_num) (fun s hs => ?_)
    have h131 := (Finset.mem_filter.mp hs).2
    refine ⟨h131, ?_⟩
    rw [h131]; simp [capFn]
  have hB_m19 : ∏ s ∈ Fm19, capFn no31 s ≤ capFn no31 524287 * (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit : ∏ s ∈ Fm19, capFn no31 s =
        (∏ s ∈ Fm19a, capFn no31 s) * (∏ s ∈ Fm31, capFn no31 s) := by
      have h1 : Fm19 = Fm19a ∪ Fm31 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fm19a, capFn no31 s ≤ capFn no31 524287 :=
      prod_singleton_cap_le no31 (x := 524287) (capFn_ge_one no31 (by norm_num))
        (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
    have hcongr : ∏ s ∈ Fm31, capFn no31 s = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
      have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      have hne126 : s ≠ 126943 := fun h => by
        have hd : 3967 ∣ s + 1 := h ▸ by norm_num
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc1, mul_one] at this; exact this.symm
        rw [hpow] at hd
        have := prime_3967.dvd_of_dvd_pow hd
        norm_num at this
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 hne524
    have hB : ∏ s ∈ Fm31, capFn no31 s ≤ (3221225472 / 3221225468 : ℚ) := by
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
        have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
        have hsI := hP_prop s hsP
        have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.2 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fm31, capFn no31 s :=
      hcap_nn Fm31 (Finset.sdiff_subset.trans (((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans (hR2R1.trans (hR1St.trans hStP))))
    exact mul_le_mul hA hB hnnB (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hR6_ne524 : ∀ s ∈ R6, s ≠ 524287 := fun s hsR6 h524 => by
    have ⟨hsR5, hsNm19⟩ := Finset.mem_sdiff.mp hsR6
    have hoc524 : ordCompl[2] (524287 + 1) = 1 := by
      have : (524287 + 1 : ℕ) = 2 ^ 19 := by norm_num
      rw [this, Nat.ordCompl_self_pow]
      exact Nat.prime_two
    exact hsNm19 (Finset.mem_filter.mpr ⟨hsR5, h524 ▸ hoc524⟩)
  have hB_c5 : ∏ s ∈ Fc5, capFn no31 s ≤ capFn no31 126943 :=
    prod_singleton_cap_le no31 (x := 126943) (capFn_ge_one no31 (by norm_num))
      (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
  have hB_c9 : ∏ s ∈ Fc9, capFn no31 s ≤ (2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ) := by
    have hcongr : ∏ s ∈ Fc9, capFn no31 s = ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsR7, _hoc⟩ := Finset.mem_filter.mp hs
      have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
      have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
    rw [hcongr]
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit : ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
        (∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
      have h1 : Fc9 = Fc9a ∪ Fc17 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (2031104 / 2031102 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; norm_num
      · have hEq : Fc9a = {2031103} := by
          ext s; simp only [Finset.mem_singleton]
          exact ⟨fun hs => (Finset.mem_filter.mp hs).2, fun h => h ▸ (Finset.mem_filter.mp hy).2 ▸ hy⟩
        rw [hEq, Finset.prod_singleton]; norm_num
    have hB : ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (779943936 / 779943932 : ℚ) := by
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsC9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc⟩ := Finset.mem_filter.mp hsC9
        have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 hsR6))))))
        have hsI := hP_prop s hsP
        have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsC9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.1 hoc with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_nonneg (fun s hs => by
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)))))))
        have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
        positivity)
    exact mul_le_mul hA hB hnnB (by norm_num)
  have hR8_std : ∀ s ∈ R8, capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro s hsR8
    have ⟨hsR7, _⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
    have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
    have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
    have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
    have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
    exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
  have hB_single : ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle := by
    exact hBsingle_cond Fsingle (fun s hs => by
      have ⟨hsR8, hex⟩ := Finset.mem_filter.mp hs
      exact ⟨hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 hsR8)))))))), hex⟩)
  have hB_high : ∏ s ∈ Fhigh, capFn no31 s ≤ Bhi := by
    have hcongr : ∏ s ∈ Fhigh, capFn no31 s = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_sdiff.mp hs).1
    rw [hcongr]
    refine hBhi_cond Fhigh (fun s hs => ?_)
    have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsR7, hsN3967⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, _⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, hsN1⟩ := Finset.mem_sdiff.mp hsR6
    have hsR4 := hR5R4 hsR5
    have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
    have hsI := hP_prop s hsP
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR4_divS s hsR4,
      fun h1 => hsN1 (Finset.mem_filter.mpr ⟨hsR5, h1⟩), fun w hw heq => ?_⟩
    by_cases hw3967 : w = 3967
    · exact hsN3967 (Finset.mem_filter.mpr ⟨hsR7, hw3967 ▸ heq⟩)
    · exact hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, Finset.mem_erase.mpr ⟨hw3967, hw⟩, heq⟩⟩)
  have hnn_F607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn_F31 := hcap_nn F31 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnn_F223 := hcap_nn F223 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnn_F8191 := hcap_nn F8191 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm17 := hcap_nn Fm17 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm19 := hcap_nn Fm19 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc5 := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc9 := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fsin := hcap_nn Fsingle ((((((((((Finset.filter_subset _ _).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fhi := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hC1 := mul_le_mul hB_607 hB_31 hnn_F31 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC2a := mul_le_mul hB_223 hB_8191 hnn_F8191 (by norm_num)
  have hC2b := mul_le_mul hB_m17 hB_m19 hnn_Fm19 (by norm_num)
  have hC2 := mul_le_mul hC2a hC2b (mul_nonneg hnn_Fm17 hnn_Fm19) (mul_nonneg (by norm_num) hB8191_nn)
  have hC3 := mul_le_mul hB_c5 hB_c9 hnn_Fc9 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC12 := mul_le_mul hC1 hC2 (mul_nonneg (mul_nonneg hnn_F223 hnn_F8191) (mul_nonneg hnn_Fm17 hnn_Fm19))
    (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
  have hC123 := (mul_le_mul hC12 hC3 (mul_nonneg hnn_Fc5 hnn_Fc9)
    (mul_nonneg (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hB8191_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) (by norm_num)))))).trans hBbase_cond
  have sub : Fsingle ⊆ Starts := fun s hs =>
    hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 (Finset.mem_filter.mp hs).1)))))))
  exact hforest.trans ((replace_fiber sub
    (fun s hs => capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hStP hs)).2.1))
    (fun s hs => cap_one 4 (le_trans (by norm_num) (hP_prop s (hStP hs)).2.1))
    hpart hC123 hB_high le_rfl hB_single hBbase_nn hnn_Fhi).trans_eq (by ring))

end SevenForest

/- Neon's base-factor packing with the certified child-chain bound from SevenForest. -/
namespace SevenForest
open MixedSupplierPacking
lemma packing_base_seven {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (h16381P : 16381 ∈ P)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, cap 4 s ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (100015685 / 100000000 : ℚ) * Bsingle := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hbase_step : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) := by
    by_cases h31 : ∃ s ∈ Starts, 31 ∣ s + 1
    · obtain ⟨s31, hs31St, hd31⟩ := h31
      have ⟨hs31P, hs31NoP⟩ := Finset.mem_filter.mp hs31St
      have hno31_child : ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r := by
        intro c hcP ⟨x, hxP, hxc⟩ r hrp hr2 hrdvd
        rcases hP_div c hcP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
        · exact le_trans (by norm_num) (hP_prop r hrP).2.1
        · have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) c hcP s31 hs31P hrdvd hd31
          exact (hs31NoP x hxP (heq ▸ hxc)).elim
        · exact le_rfl
        · norm_num
        · norm_num
        · exact le_trans (by norm_num) (hS_prime r hrS).2
      have hbaseA :
          (capFn true 19423 * capFn true 63487) *
          (((1769282 / 1769280 : ℚ) * capFn true 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkA_2a chunk_m_both (by positivity) (by norm_num)).trans chunkA_2
        have h12 := mul_le_mul chunkA_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkA_3 (by positivity) (by norm_num)).trans chunkA_base
      exact packing_non_single_seven true h3967 hS_prime hP_prop hP_odd31 (fun _ => hno31_child)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := capFn true 63487) (B8191 := capFn true 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
        (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
        (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) le_rfl (capFn_ge_one true (by norm_num))
        hbaseA (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
    · have hbaseB :
          (capFn false 19423 * (1 : ℚ)) *
          (((1769282 / 1769280 : ℚ) * capFn false 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkB_2a chunk_m_both (by positivity) (by norm_num)).trans chunkB_2
        have h12 := mul_le_mul chunkB_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)).trans chunkB_base
      exact packing_non_single_seven false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := 1) (B8191 := capFn false 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (by norm_num) (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num)
        (fun hex => (h31 hex).elim) le_rfl le_rfl (capFn_ge_one false (by norm_num))
        hbaseB (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
  refine hbase_step.trans ?_
  have hre : (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) =
      ((100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ)) * Bsingle := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right chunk_base_hi hBsingle_nn




end SevenForest

open MixedSupplierPacking
private lemma split_candidates {w : ℕ} (seven : w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17029 ∨ w=17839 ∨ w=18121 ∨ w=22531) : (w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531) ∨ (w=17029 ∨ w=18121) := by tauto

/-- Remaining primes congruent to 3 modulo 4, with supplying seed above 1,500,000. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → 64 ∣ a → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 344321 ≤ z0 ∧ ¬4 ∣ v z0 ∧ 7933 ∣ 1 + z0^(v z0) ∧
      w % 3 = 1 ∧ 15292 ≤ w ∧ w ≤ 31237 ∧ (2 * w - 1).Prime ∧ 1500000 < z0 ∧
      (w=15391 ∨ w=15619 ∨ w=16651 ∨ w=17839 ∨ w=22531)) →
    a ≤ A

/-- Remaining primes congruent to 1 modulo 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → 64 ∣ a → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 344321 ≤ z0 ∧ ¬4 ∣ v z0 ∧ 7933 ∣ 1 + z0^(v z0) ∧
      w % 3 = 1 ∧ 15292 ≤ w ∧ w ≤ 31237 ∧ (2 * w - 1).Prime ∧ 1500000 < z0 ∧
      (w=17029 ∨ w=18121)) →
    a ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1.H2 := by
  classical
  rintro ⟨A,left⟩ ⟨B,right⟩
  refine ⟨max 64 (max A B),?_⟩
  intro n
  dsimp only
  intro hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
    n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
    hcard2 hprod3967 hlarge3967 hrep7933 hsimp8191 hcard_eq3 a64 hv16381 d16381 witness
  by_cases ha_le : padicValNat 2 n ≤ 64
  · exact ha_le.trans (le_max_left _ _)
  push Not at ha_le
  obtain ⟨hpos, _hbal⟩ := up_balance_nat hn
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha64 : 64 ≤ n.factorization 2 := by rw [← hfa]; exact Nat.le_of_lt ha_le
  have hother7756 : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967S hcard4 hadm hwt hw
  have hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w := by
    intro w hw
    have hp := ((hS w).mp hw).1
    by_cases h : w = 3967
    · exact ⟨hp, h ▸ le_rfl⟩
    · exact ⟨hp, le_trans (by norm_num) (hother7756 w (Finset.mem_erase.mpr ⟨h, hw⟩))⟩
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨(hS_prime z hz).1, hadm z hz⟩

  have hsimple_of_notS : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hpNS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : n.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hpNS ((hS p).mpr ⟨hpp, hp2, (pow_dvd_pow p hge2).trans (Nat.ordProj_dvd n p)⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
  have hsmall_notS : ∀ p : ℕ, p < 3967 → p ∉ S := fun p hp hpS =>
    Nat.not_le_of_gt hp (hS_prime p hpS).2
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (lt_of_lt_of_le (by norm_num : 0 < 64) ha64).ne', hpos.ne'⟩
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_3, h3, hpos.ne'⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_5, h5, hpos.ne'⟩
  have h7pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_7, h7, hpos.ne'⟩
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_19, h19, hpos.ne'⟩
  have h31pf : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_31, h31, hpos.ne'⟩
  have h223pf : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_223, h223, hpos.ne'⟩
  have h607pf : 607 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_607, h607, hpos.ne'⟩
  have h7933pf : 7933 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_7933, Nat.dvd_of_factorization_pos (by rw [e7933]; exact one_ne_zero), hpos.ne'⟩
  have h8191pf : 8191 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_8191, Nat.dvd_of_factorization_pos (by rw [e8191]; exact one_ne_zero), hpos.ne'⟩
  have hf3 : n.factorization 3 = 1 := hsimple_of_notS 3 h3pf (by norm_num) (hsmall_notS 3 (by norm_num))
  have hf5 : n.factorization 5 = 1 := hsimple_of_notS 5 h5pf (by norm_num) (hsmall_notS 5 (by norm_num))
  have hf7 : n.factorization 7 = 1 := hsimple_of_notS 7 h7pf (by norm_num) (hsmall_notS 7 (by norm_num))
  have hf19 : n.factorization 19 = 1 := hsimple_of_notS 19 h19pf (by norm_num) (hsmall_notS 19 (by norm_num))
  have hf31 : n.factorization 31 = 1 := hsimple_of_notS 31 h31pf (by norm_num) (hsmall_notS 31 (by norm_num))
  have hf223 : n.factorization 223 = 1 := hsimple_of_notS 223 h223pf (by norm_num) (hsmall_notS 223 (by norm_num))
  have hf607 : n.factorization 607 = 1 := hsimple_of_notS 607 h607pf (by norm_num) (hsmall_notS 607 (by norm_num))
  have h7933NS : 7933 ∉ S := fun h => by
    have hle := (prime_7933.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 7933).mp h).2.2
    rw [e7933] at hle; exact Nat.not_succ_le_self 1 hle
  have h8191NS : 8191 ∉ S := fun h => by
    have hle := (prime_8191.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 8191).mp h).2.2
    rw [e8191] at hle; exact Nat.not_succ_le_self 1 hle
  have h2NS : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 7933, 8191}
  let Base : Finset ℕ := insert 2 (K0 ∪ S)
  let P : Finset ℕ := n.primeFactors \ Base
  have hS_sub_pf : S ⊆ n.primeFactors := fun w hw => by
    obtain ⟨hwp, _, hw2⟩ := (hS w).mp hw
    exact Nat.mem_primeFactors.mpr ⟨hwp, (dvd_pow_self w (by norm_num)).trans hw2, hpos.ne'⟩
  have hBase_sub : Base ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h2pf
    · rcases Finset.mem_union.mp hx' with hxK | hxS
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3pf
        · exact h5pf
        · exact h7pf
        · exact h19pf
        · exact h31pf
        · exact h223pf
        · exact h607pf
        · exact h7933pf
        · exact h8191pf
      · exact hS_sub_pf hxS
  have hdisj_K0S : Disjoint K0 S := by
    rw [Finset.disjoint_left]
    intro x hxK hxS
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsmall_notS 3 (by norm_num) hxS
    · exact hsmall_notS 5 (by norm_num) hxS
    · exact hsmall_notS 7 (by norm_num) hxS
    · exact hsmall_notS 19 (by norm_num) hxS
    · exact hsmall_notS 31 (by norm_num) hxS
    · exact hsmall_notS 223 (by norm_num) hxS
    · exact hsmall_notS 607 (by norm_num) hxS
    · exact h7933NS hxS
    · exact h8191NS hxS
  have h2not_K0S : 2 ∉ K0 ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hK | hS'
    · simp [K0] at hK
    · exact h2NS hS'
  let D : ℚ := ((1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w)
  have hD_gt1 : 1 < D := by
    have h2gt : (1 : ℚ) < (1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2 := by
      rw [one_lt_div (pow_pos (by norm_num : (0 : ℚ) < 2) _)]; linarith only []
    have hSge1 : (1 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w) :=
      one_le_prod_rat (fun w hw => by
        have hwpos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (hS_prime w hw).1.pos
        rw [one_le_div (pow_pos hwpos _)]; linarith only [])
    dsimp only [D]
    exact one_lt_mul_of_lt_of_le h2gt hSge1
  have hD_le : D ≤ (100000012 / 100000000 : ℚ) :=
    denom_bound ha64 h3967S hcard4 hother7756 (fun w hw =>
      ((hS_prime w hw).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS w).mp hw).2.2)
  have hP_prod : ∏ p ∈ P, ((p : ℚ) + 1) / p = (272665146815773 / 272610164211712 : ℚ) / D := by
    have hfull := up_prod_rat hn
    rw [← Finset.prod_sdiff hBase_sub] at hfull
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
      have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
      have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
      rw [hf1, pow_one, add_comm]
    have hK0_prod : ∏ p ∈ K0, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [K0]
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]
      rw [hf3, hf5, hf7, hf19, hf31, hf223, hf607, e7933, e8191]
      norm_num
    have hBase_prod : ∏ p ∈ Base, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        D * (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [Base]
      rw [Finset.prod_insert h2not_K0S, Finset.prod_union hdisj_K0S, hK0_prod]
      dsimp only [D]
      have h2cast : (((2 : ℕ) : ℚ)) = 2 := by norm_num
      rw [h2cast, mul_assoc, mul_comm (545220328423424 / 272665146815773 : ℚ), ← mul_assoc]
    rw [hP_eq, hBase_prod] at hfull
    have hDne : D ≠ 0 := ne_of_gt (lt_trans zero_lt_one hD_gt1)
    have hres := solve_prod_eq hDne (by norm_num : (545220328423424 / 272665146815773 : ℚ) ≠ 0) hfull
    have hdiv : (2 : ℚ) / (545220328423424 / 272665146815773 : ℚ) =
        (272665146815773 / 272610164211712 : ℚ) := by norm_num
    rw [hdiv] at hres
    exact hres
  have hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    rw [hP_prod]
    exact mul_inv_le_div (by norm_num) (lt_trans zero_lt_one hD_gt1) (by norm_num) hD_le
  have hP_hi : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (272665146815773 / 272610164211712 : ℚ) := by
    rw [hP_prod]
    exact div_le_self (by norm_num) hD_gt1.le
  obtain ⟨p79, hp79S, hp79ne, hp79n4, hp79dvd⟩ := hrep7933
  have hp79_pf : p79 ∈ n.primeFactors := hS_sub_pf hp79S
  let q81 : ℕ := 16381
  have hq81_v1 : n.factorization q81=1 := hv16381
  have hq81_dvd : 8191∣q81+1 := by decide
  have hq81_pf : q81 ∈ n.primeFactors := by
    rw [← Nat.support_factorization n, Finsupp.mem_support_iff, hq81_v1]
    exact one_ne_zero
  have hq81_notS : q81 ∉ S := fun h => by
    have hqp := Nat.prime_of_mem_primeFactors hq81_pf
    have hle := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp ((hS q81).mp h).2.2
    rw [hq81_v1] at hle; exact Nat.not_succ_le_self 1 hle
  have hq81_notB : q81 ∉ Base := by
    intro h
    rcases Finset.mem_insert.mp h with h2 | hU
    · exact (by decide : (16381 : ℕ) ≠ 2) h2
    · rcases Finset.mem_union.mp hU with hK | hS'
      · have hnot : (16381 : ℕ) ∉ ({3, 5, 7, 19, 31, 223, 607, 7933, 8191} : Finset ℕ) := by decide
        exact hnot hK
      · exact hq81_notS hS'
  have hq81P : q81 ∈ P := Finset.mem_sdiff.mpr ⟨hq81_pf, hq81_notB⟩
  have hP_full : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
      ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 19 ∣ p + 1 ∧ ¬ 7933 ∣ p + 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := by
    intro p hp
    have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
    have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hpNK0 : p ∉ K0 := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    simp only [K0, Finset.mem_insert, Finset.mem_singleton, not_or] at hpNK0
    have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
    have hno3 : ¬ 3 ∣ p + 1 := fun hd => hpNK0.2.1
      (simple_unique_supplier hn prime_3 (by norm_num) hf3 hp_pf h5pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf5]; norm_num))
    have hno5 : ¬ 5 ∣ p + 1 := fun hd => hpNK0.2.2.2.1
      (simple_unique_supplier hn prime_5 (by norm_num) hf5 hp_pf h19pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf19]; norm_num))
    have hno7 : ¬ 7 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.1
      (simple_unique_supplier hn prime_7 (by norm_num) hf7 hp_pf h223pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf223]; norm_num))
    have hno19 : ¬ 19 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.2.1
      (simple_unique_supplier hn prime_19 (by norm_num) hf19 hp_pf h607pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf607]; norm_num))
    have hno7933 : ¬ 7933 ∣ p + 1 := fun hd => hpNS
      ((simple_unique_supplier hn prime_7933 (by norm_num) e7933 hp_pf hp79_pf
        (by rw [hf1, pow_one, add_comm]; exact hd) hp79dvd) ▸ hp79S)
    have hmod3 : p % 3 = 1 := by
      have h3nd : ¬ 3 ∣ p := fun h => hpNK0.1 (((Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp h).symm)
      exact mod_three_eq_one_of_not_dvd h3nd hno3
    have hp_le : ((p : ℚ) + 1) / p ≤ 272665146815773 / 272610164211712 := by
      have h1 : ((p : ℚ) + 1) / p = ∏ x ∈ ({p} : Finset ℕ), ((x : ℚ) + 1) / x := by simp
      rw [h1]
      refine (prod_le_prod_of_subset_ge_one (Finset.singleton_subset_iff.mpr hp) (fun x hx => ?_)).trans hP_hi
      have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxp.pos
      rw [one_le_div this]; linarith only []
    have hp_ge4959 : 4959 ≤ p := by
      have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hppos (by norm_num)] at hp_le
      have hq : (4958 : ℚ) < (p : ℚ) := by linarith only [hp_le]
      exact Nat.succ_le_of_lt (by exact_mod_cast hq)
    exact ⟨hpp, hp_ge4959, hmod3, hf1, hno3, hno5, hno7, hno19, hno7933, hpNK0.2.2.2.2.2.2.2.1, hpNK0.2.2.2.2.2.2.2.2⟩
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := fun p hp =>
    let h := hP_full p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  have hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    by_contra hlt
    push Not at hlt
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    rcases hsmall r hrp (Nat.dvd_of_mem_primeFactors hr_pf) (lt_trans hlt (by norm_num)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hpI.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.2.1 hrdvd
    · exact Nat.lt_irrefl 31 hlt
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    by_cases hrB : r ∈ Base
    · rcases Finset.mem_insert.mp hrB with rfl | hrU
      · exact (hr2 rfl).elim
      · rcases Finset.mem_union.mp hrU with hrK | hrS
        · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hpI.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact (hpI.2.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrS))))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hr_pf, hrB⟩)
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_unique_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2
      (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1
      (by rw [(hP_full p₁ hp₁).2.2.2.1, pow_one, add_comm]; exact hd₁)
      (by rw [(hP_full p₂ hp₂).2.2.2.1, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hd
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_sqf_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2 (Finset.mem_sdiff.mp hp).1
      (by rw [(hP_full p hp).2.2.2.1, pow_one, add_comm]; exact hd)

  obtain ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime⟩ := witness
  have hzlarge := MixedSeed.seed_gt_1500000 hn (fun r => by rw [←hEqS]; exact hS r)
    hzlo hz3 a64 hseed heven hsrc hw3 hwlo hwhi h3 h5 h7 h19 h223 h607 n433 hsmall
  have hEqE : S.erase 3967={z,w} := by rw [hEqS]; simp [Ne.symm hzn,Ne.symm hwn]
  have hother : ∀ x ∈ S.erase 3967, 15292≤x := by
    intro x hx
    rw [hEqE] at hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact (by decide : 15292≤344321).trans hzlo
    · simpa only [Finset.mem_singleton.mp h] using hwlo
  have pack := SevenForest.packing_base_seven h3967S hcard4 hS_prime hother
    hP_prop hP_odd31 hP_div hP_uniq hP_sqf hq81P
    (Bsingle:=SevenForest.wBound w*(4500003/4500001)) (mul_nonneg
      (zero_le_one.trans (SevenForest.one_bound (le_trans (by norm_num) hwlo))) (by norm_num)) (by
      intro F hF
      apply SevenForest.two_fibers hzlarge hwlo hz3 hw3
      · intro s hs
        have h := hP_prop s (hF s hs).1
        exact ⟨h.1,h.2.1,h.2.2.1⟩
      · intro s hs
        obtain ⟨u,hu,eq⟩ := (hF s hs).2
        rw [hEqE] at hu
        rcases Finset.mem_insert.mp hu with rfl|h
        · exact Or.inl eq
        · exact Or.inr (eq.trans (Finset.mem_singleton.mp h)))
  have hwP := (hS_prime w (by rw [hEqS]; simp)).1
  have seven := SevenForest.seven_of_packing hwP hprime hw3 hwlo hwhi (hP_lo.trans pack)
  simp only [SevenForest.survivors,List.mem_cons,List.not_mem_nil,or_false] at seven
  rcases split_candidates seven with h|h
  · apply le_trans _ ((le_max_left A B).trans (le_max_right 64 (max A B)))
    exact left n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
      n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191 hcard2
      hprod3967 hlarge3967 ⟨p79,hp79S,hp79ne,hp79n4,hp79dvd⟩ hsimp8191 hcard_eq3 a64 hv16381 d16381
      ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime,hzlarge,h⟩
  · apply le_trans _ ((le_max_right A B).trans (le_max_right 64 (max A B)))
    exact right n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
      n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191 hcard2
      hprod3967 hlarge3967 ⟨p79,hp79S,hp79ne,hp79n4,hp79dvd⟩ hsimp8191 hcard_eq3 a64 hv16381 d16381
      ⟨z,w,hEqS,hzn,hwn,hzw,hz3,hseed,heven,hzlo,hn4,hsrc,hw3,hwlo,hwhi,hprime,hzlarge,h⟩


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1_H2_R1
