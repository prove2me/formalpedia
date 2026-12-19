-- Prove2me | Theorems.hex_c6.hex_7c.Thm_CVQKD_Discrete_regularized_domination
-- name    : CVQKD.Discrete.regularized_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:08:37.063406+00:00
-- url     : https://prove2.me/theorems/c67cb360-5a60-55e1-bb63-0620276ca947
-- title:
--   regularized domination (Discrete.Protocol.Regularized)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Regularized` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.regularized_domination`) establishes the formalized property **regularized domination** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.regularized_domination` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.regularized_domination {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) : let V := regularizedAdjoint hS A hδ (adjoint V).comp V ≤ (1/4:ℝ) • S`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Regularized.lean#L83-L87

import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester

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

theorem CVQKD.Discrete.regularized_domination {S : H →L[ℂ] H} (hS : S.IsPositive)
    (A : G →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    let V := regularizedAdjoint hS A hδ
    (adjoint V).comp V ≤ (1/4:ℝ) • S := by sorry
