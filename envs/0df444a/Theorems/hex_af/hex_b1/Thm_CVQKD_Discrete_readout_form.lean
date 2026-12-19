-- Prove2me | Theorems.hex_af.hex_b1.Thm_CVQKD_Discrete_readout_form
-- name    : CVQKD.Discrete.readout_form
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:00:28.633594+00:00
-- url     : https://prove2.me/theorems/afb11a7c-c475-50d0-aa81-613a1a60e869
-- title:
--   readout form (Discrete.Protocol.Readout)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Readout` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.readout_form`) establishes the formalized property **readout form** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 13 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.readout_form` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.readout_form {s : ℝ} (hs : 0 ≤ s) (ha : T.a^2 ≤ T.h) (hL : T.DiskBound s L) (ψ : Joint n E) : (∫⁻ z, ENNReal.ofReal (‖readout T L z ψ‖^2) ∂sampleMeasure n m) ≤ ENNReal.ofReal (Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Readout.lean#L50-L70

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem CVQKD.Discrete.readout_form {s : ℝ} (hs : 0 ≤ s) (ha : T.a^2 ≤ T.h)
    (hL : T.DiskBound s L) (ψ : Joint n E) :
    (∫⁻ z, ENNReal.ofReal (‖readout T L z ψ‖^2) ∂sampleMeasure n m) ≤
      ENNReal.ofReal (Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ) := by sorry
