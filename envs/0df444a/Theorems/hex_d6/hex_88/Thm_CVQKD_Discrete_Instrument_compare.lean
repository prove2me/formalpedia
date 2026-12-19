-- Prove2me | Theorems.hex_d6.hex_88.Thm_CVQKD_Discrete_Instrument_compare
-- name    : CVQKD.Discrete.Instrument.compare
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:21.655564+00:00
-- url     : https://prove2.me/theorems/d6886ad4-5b9e-5f20-98bb-3f2fd9d0b5fc
-- title:
--   compare (Discrete.Projection.Trace)
-- statement:
--   In the `CVQKD.Discrete.Projection.Trace` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Instrument.compare`) establishes the following result: Any bound valid for the branch trace roots gives the distance of the globally capped densities, even if the second field initially has mass greater than one.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Instrument.compare` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Instrument.compare {u v : X → J → H} (hu : Integrable (fun z => D.emit (u z)) μ) (hu' : ∀ j, AEStronglyMeasurable (fun z => u z j) μ) (hv' : ∀ j, AEStronglyMeasurable (fun z => v z j) μ) {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ W : J → H →L[ℂ] H, (∀ a, ∑ j, ‖W j a‖^2 = ‖a‖^2) → (∫⁻ z, ∑ j, mass (W j (u z j - v z j)) ∂μ) ≤ ENNReal.ofReal δ) : let x := fun z => D.emit (u z) let y := fun z => D.emit (v z) I...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Trace.lean#L21-L55

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
variable (D : Instrument H J E)

theorem CVQKD.Discrete.Instrument.compare {u v : X → J → H}
    (hu : Integrable (fun z => D.emit (u z)) μ)
    (hu' : ∀ j, AEStronglyMeasurable (fun z => u z j) μ)
    (hv' : ∀ j, AEStronglyMeasurable (fun z => v z j) μ)
    {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ W : J → H →L[ℂ] H, (∀ a, ∑ j, ‖W j a‖^2 = ‖a‖^2) →
      (∫⁻ z, ∑ j, mass (W j (u z j - v z j)) ∂μ) ≤ ENNReal.ofReal δ) :
    let x := fun z => D.emit (u z)
    let y := fun z => D.emit (v z)
    Integrable y μ ∧ (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ := by sorry
