-- Prove2me | Theorems.hex_99.hex_d3.Thm_CVQKD_Channels_finiteSourceOutput_conditional
-- name    : CVQKD.Channels.finiteSourceOutput_conditional
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:40.540402+00:00
-- url     : https://prove2.me/theorems/99d3d917-4083-59b2-b40b-ce3d926db682
-- title:
--   finite Source Output conditional (Channels.ConditionalSource)
-- statement:
--   In the `CVQKD.Channels.ConditionalSource` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Channels.finiteSourceOutput_conditional`) establishes the formalized property **finite Source Output conditional** within the whole-block trace-class CPTP attack channels and prepare-and-measure density models framework.
--
--   Module context: Exact conditional mixed source identity. Limits of channel inputs use the genuine Hermitian trace norm and its proved continuous channel action.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 15 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Channels.finiteSourceOutput_conditional` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Channels.finiteSourceOutput_conditional (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) (x : Space (Fin n)) : crossMap (eveBra x) (eveBra x) (finiteSourceOutput n p N L) = N.map (rankOneTC (conditionalCutoff n p L x) (conditionalCutoff n p L x))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/ConditionalSource.lean#L63-L68

import Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt

noncomputable section
/-! Exact conditional mixed source identity. Limits of channel inputs use the
genuine Hermitian trace norm and its proved continuous channel action. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Channels.finiteSourceOutput_conditional (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) (x : Space (Fin n)) :
    crossMap (eveBra x) (eveBra x) (finiteSourceOutput n p N L) =
      N.map (rankOneTC (conditionalCutoff n p L x) (conditionalCutoff n p L x)) := by sorry
