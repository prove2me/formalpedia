-- Prove2me | Theorems.hex_d2.hex_a7.Thm_OpenProblems_QEDE005_lamP_hasDerivAt
-- name    : OpenProblems.QEDE005.lamP_hasDerivAt
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-30T18:23:55.573796+00:00
-- url     : https://prove2.me/theorems/d2a72777-9a2e-5843-a2d4-06e9c29745ef
-- title:
--   QED-E005: differentiability of the area-normalised superellipse eigenvalue
-- statement:
--   Let $U_p=\{(x,y)\in\mathbb{R}^2: |x|^p+|y|^p<1\}$ and let $\lambda_1(U_p)$ be the Rayleigh--Ritz first Dirichlet eigenvalue of $U_p$. Write $\Lambda(p)=\lambda_1(U_p)\,|U_p|$ for the area-normalised eigenvalue. The theorem asserts that $\Lambda$ is differentiable at every $p>2$, with derivative $\Lambda'(p)$ (the Hadamard shape derivative of the eigenvalue along the superellipse family, including the area-normalisation term). This is the technical differentiability input needed to deduce strict monotonicity of $\Lambda$ from positivity of its derivative.
-- source:
--   QED-E005, https://floration.github.io/QED/#QED-E005; Prove2Me mission QED-E005 (OpenProblems.QEDE005.claim).

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005

open MeasureTheory

namespace OpenProblems.QEDE005
noncomputable section

theorem lamP_hasDerivAt {p : ℝ} (hp : 2 < p) :
    HasDerivAt LamP (deriv LamP p) p := by sorry

end
end OpenProblems.QEDE005
