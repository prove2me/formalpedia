-- Prove2me | Theorems.hex_b6.hex_a7.Thm_CVQKD_Discrete_mixed_tail
-- name    : CVQKD.Discrete.mixed_tail
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:26.511047+00:00
-- url     : https://prove2.me/theorems/b6a733a5-bb90-5baa-8d2c-db86593bab24
-- title:
--   mixed tail (Discrete.Protocol.Columns)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Columns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.mixed_tail`) establishes the formalized property **mixed tail** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 14, importing 12 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.mixed_tail` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.mixed_tail {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0) (hL : T.DiskBound s L) (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ) (ht : realTrace ρ ≤ 1) : (∫ z, realTrace (readDensity T L z (sandwichMap (1 - evePhotonCutoff K) ρ)) ∂sampleMeasure n m) ≤ cutoffCharge n K s (T.exponent s)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Columns.lean#L107-L114

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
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
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
variable [SeparableSpace E]

theorem CVQKD.Discrete.mixed_tail {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0)
    (hL : T.DiskBound s L) (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (ht : realTrace ρ ≤ 1) :
    (∫ z, realTrace (readDensity T L z (sandwichMap (1 - evePhotonCutoff K) ρ))
      ∂sampleMeasure n m) ≤ cutoffCharge n K s (T.exponent s) := by sorry
