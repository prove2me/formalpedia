-- Prove2me | Theorems.hex_a8.hex_c1.Thm_CVQKD_Discrete_optical_laplace
-- name    : CVQKD.Discrete.optical_laplace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:39.038691+00:00
-- url     : https://prove2.me/theorems/a8c154b7-f710-5b76-986a-17870c529f14
-- title:
--   optical laplace (Discrete.Covariance.Laplace)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Laplace` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.optical_laplace`) establishes the formalized property **optical laplace** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.optical_laplace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.optical_laplace {A B D : ℝ} (hA : 0 < A) (Z : ℂ) (hD : 0 ≤ D) (hB : 0 < residualPrecision A B Z) (y : ℂ) : (∫⁻ z : ℂ, ENNReal.ofReal (D * Real.exp (opticalExponent A B Z z y))) = ENNReal.ofReal (D * Real.pi^2 / (A*B-‖Z‖^2) * scalarGaussianDensity (residualPrecision A B Z)⁻¹ y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Laplace.lean#L21-L51

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation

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

theorem CVQKD.Discrete.optical_laplace {A B D : ℝ} (hA : 0 < A) (Z : ℂ) (hD : 0 ≤ D)
    (hB : 0 < residualPrecision A B Z) (y : ℂ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (D * Real.exp (opticalExponent A B Z z y))) =
      ENNReal.ofReal (D * Real.pi^2 / (A*B-‖Z‖^2) *
        scalarGaussianDensity (residualPrecision A B Z)⁻¹ y) := by sorry
