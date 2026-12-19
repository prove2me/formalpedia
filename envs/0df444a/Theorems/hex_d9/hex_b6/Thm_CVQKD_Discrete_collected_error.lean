-- Prove2me | Theorems.hex_d9.hex_b6.Thm_CVQKD_Discrete_collected_error
-- name    : CVQKD.Discrete.collected_error
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:12.334879+00:00
-- url     : https://prove2.me/theorems/d9b60eb5-feff-5ef4-bbbe-9ba693c754f0
-- title:
--   collected error (Discrete.Assembly.Damage)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Damage` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.collected_error`) establishes the formalized property **collected error** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 15 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.collected_error` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.collected_error [IsProbabilityMeasure μ] {b : X → ℂ} {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G) {c t : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n) (hp : ∀ᵐ x ∂μ, (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) (F x - G x) r y))) ≤ ENNReal.ofReal (Real.pi^n * t)) : (∫⁻ z, ∑ j, mass (W j (assembled T L ...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Damage.lean#L23-L49

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

theorem CVQKD.Discrete.collected_error [IsProbabilityMeasure μ] {b : X → ℂ}
    {F G : X → Wave n} (hb : MemLp b 2 μ) (hf : boundedRows μ L F) (hg : boundedRows μ L G)
    {c t : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c)
    (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hp : ∀ᵐ x ∂μ,
      (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j (rotatedRow L (U j) (F x - G x) r y))) ≤
        ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j
      (assembled T L U μ b F z j - assembled T L U μ b G z j)) ∂sampleMeasure n m) ≤
        ENNReal.ofReal (c*t) := by sorry
