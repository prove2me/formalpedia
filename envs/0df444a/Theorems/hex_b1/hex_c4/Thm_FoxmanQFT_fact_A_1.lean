-- Prove2me | Theorems.hex_b1.hex_c4.Thm_FoxmanQFT_fact_A_1
-- name    : FoxmanQFT.fact_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:03.307662+00:00
-- url     : https://prove2.me/theorems/b1c4c2d4-21b1-53c1-81a9-1533581b93c4
-- title:
--   Fact A.1 — inverse of a perturbed identity
-- statement:
--   Let $G$ be a square complex matrix with $\|G-I\|_\infty\le\varepsilon<1$, where $\|\cdot\|_\infty$ is the operator norm induced by the 2-norm. Then $G$ is invertible and
--   $$\|G^{-1}-I\|_\infty\le\frac{\varepsilon}{1-\varepsilon}.$$
--
--   Differences from the source:
--   - encoding: a matrix of dimension d → a matrix indexed by a finite type; reason: same objects
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Fact A.1, p. 53

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

/-- Fact A.1 (arXiv:2605.05337v2, p. 53): if `‖G - I‖_∞ ≤ ε < 1` (operator norm induced by the
2-norm), then `G` is invertible and `‖G⁻¹ - I‖_∞ ≤ ε/(1-ε)`. -/
theorem fact_A_1 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (ε : ℝ)
    (hG : QAlgorithms.specNorm (G - 1) ≤ ε) (hε : ε < 1) :
    IsUnit G ∧ QAlgorithms.specNorm (G⁻¹ - 1) ≤ ε / (1 - ε) := by sorry

end FoxmanQFT
