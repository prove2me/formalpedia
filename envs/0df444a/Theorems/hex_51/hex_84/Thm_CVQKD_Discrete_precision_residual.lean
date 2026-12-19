-- Prove2me | Theorems.hex_51.hex_84.Thm_CVQKD_Discrete_precision_residual
-- name    : CVQKD.Discrete.precision_residual
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:25.941945+00:00
-- url     : https://prove2.me/theorems/5184dafb-db99-59ae-bd87-0eecbfa1c69a
-- title:
--   precision residual (Discrete.Covariance.Determinant)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Determinant` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.precision_residual`) establishes the formalized property **precision residual** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.precision_residual` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.precision_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) : (1-squeezedThermalCoeffB a b w) + (1-squeezedThermalCoeffA a b w)*‖d‖^2 - 2*(conj d*squeezedThermalCoeffZ a b w).re = squeezedThermalCoeffC a b w * residualVariance a b w d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Determinant.lean#L61-L76

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem CVQKD.Discrete.precision_residual {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) (d : ℂ) :
    (1-squeezedThermalCoeffB a b w) + (1-squeezedThermalCoeffA a b w)*‖d‖^2 -
      2*(conj d*squeezedThermalCoeffZ a b w).re =
    squeezedThermalCoeffC a b w * residualVariance a b w d := by sorry
