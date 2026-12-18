-- Prove2me | Theorems.hex_b7.hex_6e.Thm_HotellingEq_lemma_5
-- name    : HotellingEq.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:59.834607+00:00
-- url     : https://prove2.me/theorems/b76e6997-0d8e-5a2d-9b74-268be633ce7e
-- title:
--   Lemma 5 — best responses on a continuous interval in polynomial time
-- statement:
--   For a Section 3 instance and any two points p < q of [0, R] ∪ {±∞} (in particular two consecutive candidates of a profile), Lemma 5's procedure outputs nothing iff (p, q) ∩ [0, R] is empty, and otherwise outputs a point z ∈ (p, q) ∩ [0, R] with its utility v = u(z, {p, z, q}) that is at least the utility of every point of (p, q) ∩ [0, R], i.e. best-u(p, q) and a best response; its cost is polynomial in the instance.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - generalization: an interval (s_i, s_{i+1}) between two consecutive candidates of a profile S → every pair p < q in [0, R] ∪ {±∞}; reason: the procedure depends only on (p, q); every consecutive pair of a profile is such a pair
--   - generalization: time poly(|I|) → cost ≤ C·(|Pv| + 1)^k with universal C, k (unit-cost count of the explicit procedure); reason: |Pv| ≤ |I|, so the bound implies poly(|I|); the unit-cost model is the paper's count
--   - encoding: best-u(si, si+1) and best-r(si, si+1) → an Option: none iff (p, q) ∩ [0, R] = ∅; otherwise (v, z) with z attaining v; reason: the max of an empty set is not defined
-- source:
--   arXiv:2412.12523v2, Lemma 5, p. 21

import Definitions.hex_89.hex_a6.Def_HotellingEq_decideSec3

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 5 (PDF p. 21): for any two points `p < q` of `[0, R] ∪ {±∞}` (in particular two consecutive candidates), Lemma 5's procedure computes `best-u(p, q)` and a best response over the continuous `(p, q) ∩ [0, R]` in time polynomial in the instance. -/
theorem lemma_5 : ∃ C : ℝ, ∃ k : ℕ, ∀ (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ),
    (∀ a : ℝ, p = (a : WithBot ℝ) → a ∈ I.Pc) → (∀ b : ℝ, q = (b : WithTop ℝ) → b ∈ I.Pc) →
    (∀ a b : ℝ, p = (a : WithBot ℝ) → q = (b : WithTop ℝ) → a < b) →
      ((lemma5Proc I p q).val = none ↔ ∀ z ∈ I.Pc, ¬ InOpen p q z) ∧
      (∀ v z : ℝ, (lemma5Proc I p q).val = some (v, z) →
        z ∈ I.Pc ∧ InOpen p q z ∧ v = utilTriple I.μ p z q ∧ BestUBound I.μ I.Pc p q v) ∧
      ((lemma5Proc I p q).cost : ℝ) ≤ C * ((I.Pv.card : ℝ) + 1) ^ k := by sorry

end HotellingEq
