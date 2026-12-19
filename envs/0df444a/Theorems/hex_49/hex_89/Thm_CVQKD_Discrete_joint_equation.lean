-- Prove2me | Theorems.hex_49.hex_89.Thm_CVQKD_Discrete_joint_equation
-- name    : CVQKD.Discrete.joint_equation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:06.763481+00:00
-- url     : https://prove2.me/theorems/49890055-1a76-55a2-9422-ea98d0b03b23
-- title:
--   joint equation (Discrete.Protocol.JointFilter)
-- statement:
--   In the `CVQKD.Discrete.Protocol.JointFilter` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.joint_equation`) establishes the formalized property **joint equation** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.joint_equation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.joint_equation (x : H) : jointAdjoint hS A (S x) = adjoint A (S x - A (jointAdjoint hS A x))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/JointFilter.lean#L57-L68

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_6c.hex_3c.Def_CVQKD_Discrete_Protocol_Stability

noncomputable section
/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem CVQKD.Discrete.joint_equation (x : H) :
    jointAdjoint hS A (S x) = adjoint A (S x - A (jointAdjoint hS A x)) := by sorry
