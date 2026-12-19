-- Prove2me | Theorems.hex_d7.hex_15.Thm_CVQKD_Discrete_slice_optical
-- name    : CVQKD.Discrete.slice_optical
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:26.015142+00:00
-- url     : https://prove2.me/theorems/d715e4a1-2fce-5820-bd40-936c50c5de4c
-- title:
--   slice optical (Discrete.Covariance.Slice)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Slice` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.slice_optical`) establishes the formalized property **slice optical** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 11 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.slice_optical` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.slice_optical (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) : gaussianDensity 1 (bobVariance Λ) y * ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2 = Real.pi⁻¹ * (unconditionalWeight Λ k)^2 * ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Slice.lean#L41-L59

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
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

theorem CVQKD.Discrete.slice_optical (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) :
    gaussianDensity 1 (bobVariance Λ) y *
      ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2 =
    Real.pi⁻¹ * (unconditionalWeight Λ k)^2 *
      ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2 := by sorry
