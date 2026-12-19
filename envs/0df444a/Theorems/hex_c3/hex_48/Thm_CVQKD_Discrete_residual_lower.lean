-- Prove2me | Theorems.hex_c3.hex_48.Thm_CVQKD_Discrete_residual_lower
-- name    : CVQKD.Discrete.residual_lower
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:41.246956+00:00
-- url     : https://prove2.me/theorems/c3483120-a918-5792-ba7e-efc3c9f4dfe4
-- title:
--   residual lower (Discrete.Correction.Correction)
-- statement:
--   In the `CVQKD.Discrete.Correction.Correction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.residual_lower`) establishes the formalized property **residual lower** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.residual_lower` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.residual_lower {c x : ℝ} (hx : 0 < x) (hx' : x < 1) (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c) (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) : let t := conditionalRatio Λ 1/(1-t) + c*t/(1-t)^2 ≤ warmResidual Λ x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Correction.lean#L20-L41

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem CVQKD.Discrete.residual_lower {c x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : 0 ≤ c) (hca : SlopeTest (unconditionalFirstRatio Λ) x c)
    (hcb : SlopeTest (unconditionalSecondRatio Λ) x c) :
    let t := conditionalRatio Λ
    1/(1-t) + c*t/(1-t)^2 ≤ warmResidual Λ x := by sorry
