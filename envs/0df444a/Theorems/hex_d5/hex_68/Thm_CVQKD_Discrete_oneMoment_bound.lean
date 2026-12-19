-- Prove2me | Theorems.hex_d5.hex_68.Thm_CVQKD_Discrete_oneMoment_bound
-- name    : CVQKD.Discrete.oneMoment_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:20.92726+00:00
-- url     : https://prove2.me/theorems/d56878f1-a5ec-549e-a3b7-16f1c2a89fb4
-- title:
--   one Moment bound (Discrete.Covariance.Summation)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Summation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.oneMoment_bound`) establishes the formalized property **one Moment bound** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 9, importing 5 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.oneMoment_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.oneMoment_bound {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) : oneMoment Λ x y ≤ ∫⁻ z : ℂ, ENNReal.ofReal (windowScale Λ x r * Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Summation.lean#L66-L77

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem CVQKD.Discrete.oneMoment_bound {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) :
    oneMoment Λ x y ≤ ∫⁻ z : ℂ, ENNReal.ofReal (windowScale Λ x r *
      Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0))) := by sorry
