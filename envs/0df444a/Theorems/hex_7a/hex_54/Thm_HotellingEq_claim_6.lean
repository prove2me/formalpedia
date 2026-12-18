-- Prove2me | Theorems.hex_7a.hex_54.Thm_HotellingEq_claim_6
-- name    : HotellingEq.claim_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:53.358008+00:00
-- url     : https://prove2.me/theorems/7a5457ce-0d82-5398-b165-9cc5b01ada05
-- title:
--   Claim 6 (proof of Lemma 2) — no reflection of s_{i−2} in [y, z_max]
-- statement:
--   In Case II of the proof of Lemma 2 (candidate i − 1 has a better deviation y ∈ (s_{i−2}, x) in S′), the set Z is nonempty and no b ∈ B(s_{i−2}, Pv) lies in [y, z_max].
--
--   Differences from the source:
--   - encoding: a statement inside a proof → the proof's context as explicit hypotheses; reason: the claim is only meaningful in that context
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
--   - encoding: no b ∈ B(s_{i−2}, Pv) in [y, z_max] → ∀ b ∈ B(s_{i−2}, Pv), ∀ z ∈ Z, ¬(y ≤ b ≤ z); reason: avoids max of a possibly empty set; equivalent since Z is nonempty
--   - generalization: Claim 6 asserts only the statement about B(s_{i−2}, Pv) → also Z ≠ ∅ ("Similar to the proof of Claim 4, we can show that Z is non-empty", PDF 25); reason: z_max is defined only for Z ≠ ∅; the added conjunct implies nothing weaker and the printed claim is the second conjunct
-- source:
--   arXiv:2412.12523v2, Claim 6 (proof of Lemma 2), p. 25

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 6 (proof of Lemma 2, Case II, PDF p. 25): if candidate `i − 1` has a better deviation `y ∈ (s_{i−2}, x)` in `S′`, then `Z` is nonempty and no `b ∈ B(s_{i−2}, Pv)` lies in `[y, z_max]`. -/
theorem claim_6 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (hsA : s ∉ barrierRight I.Pv S s) (x : ℝ)
    (hx : x ∈ I.Pc) (hsx : s < x) (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hA : Disjoint (barrierRight I.Pv S s) (Set.Icc s x))
    (k : ℝ) (hk : leftNbr S s = (k : WithBot ℝ)) (y : ℝ) (hy : y ∈ I.Pc)
    (hyl : leftNbr2 S s < (y : WithBot ℝ)) (hyx : y < x) (hyS : y ∉ moveTo S s x)
    (hdev : utilSet I.μ (moveTo S s x) k < utilSet I.μ (insert y ((moveTo S s x).erase k)) y) :
    ({q : ℝ | q ∈ reflSet I.Pv s ∧ y ≤ q ∧ q ≤ y + (x - s)}).Nonempty ∧
      ∀ b ∈ reflBot I.Pv (leftNbr2 S s), ∀ z ∈ {q : ℝ | q ∈ reflSet I.Pv s ∧ y ≤ q ∧ q ≤ y + (x - s)}, ¬ (y ≤ b ∧ b ≤ z) := by sorry

end HotellingEq
