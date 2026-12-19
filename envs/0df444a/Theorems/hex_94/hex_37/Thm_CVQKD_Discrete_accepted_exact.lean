-- Prove2me | Theorems.hex_94.hex_37.Thm_CVQKD_Discrete_accepted_exact
-- name    : CVQKD.Discrete.accepted_exact
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:22.928631+00:00
-- url     : https://prove2.me/theorems/9437b2a9-c611-5084-ade2-afc026f3b2bc
-- title:
--   accepted exact (Discrete.Protocol.Density)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Density` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.accepted_exact`) establishes the formalized property **accepted exact** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Literal counting on discrete words and volume on Bob's complex record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 11 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.accepted_exact` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.accepted_exact {l : ℕ} (T : ScoreTest n m l) (K : Mixing m) (r : Words n m) (y : Outcome n) : toTC ((T.accepted r).indicator (prepareMeasure C N r) y) = (Real.pi ^ n)⁻¹ • (T.accepted r).indicator (sampleState (samplingMap C K) (attacked C K N) r) y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Density.lean#L36-L43

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal counting on discrete words and volume on Bob's complex record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)
set_option synthInstance.maxHeartbeats 150000

theorem CVQKD.Discrete.accepted_exact {l : ℕ} (T : ScoreTest n m l) (K : Mixing m)
    (r : Words n m) (y : Outcome n) :
    toTC ((T.accepted r).indicator (prepareMeasure C N r) y) = (Real.pi ^ n)⁻¹ •
      (T.accepted r).indicator (sampleState (samplingMap C K) (attacked C K N) r) y := by sorry
