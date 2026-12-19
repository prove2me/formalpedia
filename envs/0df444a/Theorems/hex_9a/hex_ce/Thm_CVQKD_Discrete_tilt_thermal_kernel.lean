-- Prove2me | Theorems.hex_9a.hex_ce.Thm_CVQKD_Discrete_tilt_thermal_kernel
-- name    : CVQKD.Discrete.tilt_thermal_kernel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:13.982275+00:00
-- url     : https://prove2.me/theorems/9ace0cd3-eb92-540b-bd35-46c05c8e4078
-- title:
--   tilt thermal kernel (Discrete.Covariance.Tilt)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Tilt` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tilt_thermal_kernel`) establishes the formalized property **tilt thermal kernel** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 8 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tilt_thermal_kernel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tilt_thermal_kernel {r : ℝ} (h : 0 < r) (h1 : r < 1) (m z t : ℂ) : bargmann z ((1-r : ℂ) • tiltEffect r⁻¹ (tiltCenter r m) (tiltOffset r m) (oneModeCoherent t)) = bargmann z ((r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent t))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Tilt.lean#L29-L50

import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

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

theorem CVQKD.Discrete.tilt_thermal_kernel {r : ℝ} (h : 0 < r) (h1 : r < 1) (m z t : ℂ) :
    bargmann z ((1-r : ℂ) • tiltEffect r⁻¹ (tiltCenter r m) (tiltOffset r m)
      (oneModeCoherent t)) =
      bargmann z ((r:ℂ) • operator (displacedThermalOperator r m) (oneModeCoherent t)) := by sorry
