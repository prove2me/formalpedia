-- Prove2me | Theorems.hex_d5.hex_85.Thm_DoubleDiagonal_theorem_5
-- name    : DoubleDiagonal.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:04.039482+00:00
-- url     : https://prove2.me/theorems/d585f8b9-47d5-59a1-8635-01238c5f260d
-- title:
--   Theorem 5 — the threshold decreases in α_L
-- statement:
--   Under Assumption 2, the threshold $\alpha_L\mapsto a^*(\alpha_L)$ (the zero of $\Psi(\cdot,\alpha_L)$, Theorem 4) is differentiable at every $\alpha_L\in(0,1)$ with negative derivative (38), and it is strictly decreasing on $(0,1)$.
--
--   Differences from the source:
--   - encoding: a*(α_L), the unique zero of Ψ(·, α_L) on (0, ∞) → thresholdA α_L, a chosen a > 0 with Ψ(a, α_L) = 0 (Classical.epsilon); reason: Theorem 4 proves the zero exists and is unique, so the choice is the paper's a*(α_L)
--   - encoding: Ψ = ℬ_DD + ℬ_TSRN with ℬ derivatives (Definition 3, §7.4) → Ψ built from derivWithin within ε ≥ 0; reason: derivWithin is the derivative whenever it exists; its existence is asserted in Theorems 2 and 3
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Theorem 5, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold

namespace DoubleDiagonal

/-- Theorem 5 (arXiv:2610.41294v1, p. 14).  Under Assumption 2, the threshold `a*(α_L)` (the
zero of `Ψ(·, α_L)`, Theorem 4) is differentiable in `α_L` with `da*/dα_L < 0` at every
`α_L ∈ (0, 1)` (38), and is strictly decreasing on `(0, 1)`. -/
theorem theorem_5 :
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, d < 0 ∧ HasDerivAt thresholdA d αL) ∧
    StrictAntiOn thresholdA (Set.Ioo 0 1) := by sorry

end DoubleDiagonal
