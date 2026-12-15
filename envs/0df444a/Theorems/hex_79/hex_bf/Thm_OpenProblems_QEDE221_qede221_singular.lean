-- Prove2me | Theorems.hex_79.hex_bf.Thm_OpenProblems_QEDE221_qede221_singular
-- name    : OpenProblems.QEDE221.qede221_singular
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:52:33.265713+00:00
-- url     : https://prove2.me/theorems/79bf7b9c-6a08-5f04-8a64-a1d732bf7acf
-- title:
--   QED-E221 hyperbolic square peg: non-differentiable branch
-- statement:
--   Every Jordan curve in the hyperbolic upper half-plane whose $1$-periodic
--   parametrization $\gamma:\mathbb{R}\to\mathbb{C}$ is not differentiable in the
--   Euclidean sense inscribes a regular hyperbolic quadrilateral.
-- source:
--   QED-E221 (QED board problem; arXiv:2507.07945v1), formalized in Definitions.Def_QED_E221; decomposition of the Jordan-curve claim by differentiability of the parametrization.

import Mathlib
import Definitions.hex_43.hex_29.Def_QED_E221

noncomputable section
namespace OpenProblems.QEDE221

theorem qede221_singular :
    ∀ γ : ℝ → ℂ, IsJordanCurve γ → ¬ Differentiable ℝ γ → InscribesRegularQuad γ := by
  sorry

end OpenProblems.QEDE221

end
