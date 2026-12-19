-- Prove2me | Theorems.hex_59.hex_34.Thm_CVQKD_Discrete_output_trace
-- name    : CVQKD.Discrete.output_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:28.656611+00:00
-- url     : https://prove2.me/theorems/5934ebdf-20ca-5d0d-9f49-78c5695716f1
-- title:
--   output trace (Discrete.Protocol.Flags)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Flags` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.output_trace`) establishes the formalized property **output trace** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 14 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.output_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.output_trace (ψ : Joint n H) (y : Outcome n) : ∑ r, realTrace (outputField T L D U ψ (y,r)) = retainedDensity T L D.map U ψ y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Flags.lean#L100-L109

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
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
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
variable (D : Instrument H J E) (U : J → ModeUnitary n)

theorem CVQKD.Discrete.output_trace (ψ : Joint n H) (y : Outcome n) :
    ∑ r, realTrace (outputField T L D U ψ (y,r)) = retainedDensity T L D.map U ψ y := by sorry
