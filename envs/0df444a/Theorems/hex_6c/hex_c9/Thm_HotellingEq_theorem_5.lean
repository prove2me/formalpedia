-- Prove2me | Theorems.hex_6c.hex_c9.Thm_HotellingEq_theorem_5
-- name    : HotellingEq.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:12.01862+00:00
-- url     : https://prove2.me/theorems/6cc940c2-26a6-522c-95d2-29643939e9d2
-- title:
--   Theorem 5 — deciding equilibrium existence in O(m|χ|^16|Pv|^2)
-- statement:
--   For a Section 3 instance with m ≥ 1 candidates, the dynamic program over χ with Lemma 5's continuous best responses decides whether an equilibrium exists using at most C·m·|χ|^16·|Pv|^2 unit-cost operations, and |χ| ≤ C′·m·R, for universal constants C, C′.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: m candidates → 1 ≤ m; reason: an instance has at least one candidate; the table is indexed by i ∈ [m]
--   - reading: Algorithm 5 line 8: s_{i+2} ranges over Pc → for i = m − 1 the next position s_{i+2} is s_{m+1} = +∞; reason: Algorithm 4 sets T(m, ·) only for s_{m+1} = +∞; with s_{i+2} ∈ Pc every T(m − 1, ·) would stay 0
--   - reading: Algorithm 5 as printed has no return line → the program answers the final test of PDF 7: some T(1, −∞, s1, s2, min-u, max-d) = 1; reason: the Section 2 text (PDF 7) and the proof of Theorem 1 (PDF 19) state this test
--   - encoding: best-u over an empty (p, q) ∩ [0, R] inside the algorithm → 0; reason: utilities are ≥ 0
--   - reading: min-u, max-d ∈ V (utilities of triples) → V̂ = all triple utilities over χ ∪ {±∞} together with every continuous best-u(l, r), l < r in χ ∪ {±∞}; reason: with continuous best responses max-d need not be a triple utility; |V̂| = O(|χ|³) as in the proof's count
--   - reading: "time O(m|χ|^16|Pv|^2)" in the "Turing model" → unit-cost count of the explicit program, ≤ C·m·|χ|^16·|Pv|^2 with |χ| the cardinality of the set χ; |χ| = O(mR) as ∃ C′, |χ| ≤ C′·m·R for m, R ≥ 1; reason: every count in the paper is a count of operations; O(·) with a universal constant
-- source:
--   arXiv:2412.12523v2, Theorem 5, p. 9

import Definitions.hex_89.hex_a6.Def_HotellingEq_decideSec3

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Theorem 5 (PDF p. 9): the dynamic program over `χ` with Lemma 5's continuous best responses decides existence of an equilibrium with `O(m|χ|^16|Pv|^2)` unit-cost operations, and `|χ| = O(mR)`. -/
theorem theorem_5 : ∃ C C' : ℝ,
    (∀ (I : IntInstance) (m : ℕ), 1 ≤ m →
      ((decideSec3 I m).val = true ↔ ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) ∧
      ((decideSec3 I m).cost : ℝ) ≤
        C * (m : ℝ) * ((chi I.R m).ncard : ℝ) ^ 16 * (I.Pv.card : ℝ) ^ 2) ∧
    ∀ R m : ℕ, 1 ≤ R → 1 ≤ m → ((chi R m).ncard : ℝ) ≤ C' * (m : ℝ) * (R : ℝ) := by sorry

end HotellingEq
