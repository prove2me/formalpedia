-- Prove2me | Theorems.hex_a2.hex_cf.Thm_CVQKD_Discrete_optical_diagonal
-- name    : CVQKD.Discrete.optical_diagonal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:15.267028+00:00
-- url     : https://prove2.me/theorems/a2cf8fdb-5592-5601-94cf-5df204b39833
-- title:
--   optical diagonal (Discrete.Covariance.Diagonal)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Diagonal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.optical_diagonal`) establishes the formalized property **optical diagonal** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.optical_diagonal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.optical_diagonal (a b : ℝ) (w z y : ℂ) : (squeezedThermalKernel a b w (z,conj y) (z,conj y)).re = squeezedThermalCoeffC a b w * Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w) (1-squeezedThermalCoeffB a b w) (squeezedThermalCoeffZ a b w) z y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Diagonal.lean#L22-L48

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm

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

theorem CVQKD.Discrete.optical_diagonal (a b : ℝ) (w z y : ℂ) :
    (squeezedThermalKernel a b w (z,conj y) (z,conj y)).re =
      squeezedThermalCoeffC a b w *
        Real.exp (opticalExponent (1-squeezedThermalCoeffA a b w)
          (1-squeezedThermalCoeffB a b w) (squeezedThermalCoeffZ a b w) z y) := by sorry
