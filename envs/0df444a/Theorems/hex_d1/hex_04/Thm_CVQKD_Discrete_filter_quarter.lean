-- Prove2me | Theorems.hex_d1.hex_04.Thm_CVQKD_Discrete_filter_quarter
-- name    : CVQKD.Discrete.filter_quarter
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:09:17.630599+00:00
-- url     : https://prove2.me/theorems/d104f113-7de4-52b3-be01-3b80c28bd08a
-- title:
--   filter quarter (Discrete.Protocol.Sylvester)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Sylvester` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.filter_quarter`) establishes the following result: Operator version, including non-faithful references.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.filter_quarter` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.filter_quarter (S : H →L[ℂ] H) (hS : S.IsPositive) (A : G →L[ℂ] H) (V : H →L[ℂ] G) {δ : ℝ} (hδ : 0 < δ) (he : FilterEquation S A V δ) : (adjoint V).comp V ≤ (1/4:ℝ) • S`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Sylvester.lean#L83-L104

import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester
import Definitions.hex_15.hex_d6.Def_CVQKD_Discrete_Protocol_Variational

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

theorem CVQKD.Discrete.filter_quarter (S : H →L[ℂ] H) (hS : S.IsPositive)
    (A : G →L[ℂ] H) (V : H →L[ℂ] G) {δ : ℝ} (hδ : 0 < δ)
    (he : FilterEquation S A V δ) :
    (adjoint V).comp V ≤ (1/4:ℝ) • S := by sorry
