-- Prove2me | Theorems.hex_bd.hex_11.Thm_CVQKD_Channels_sourceState_alice
-- name    : CVQKD.Channels.sourceState_alice
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:38.353996+00:00
-- url     : https://prove2.me/theorems/bd11fb3f-897b-586a-bcc9-e13e6c6480e6
-- title:
--   source State alice (Channels.ConditionalSource)
-- statement:
--   In the `CVQKD.Channels.ConditionalSource` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Channels.sourceState_alice`) establishes the following result: Exact optical source replacement before Bob's measurement, retaining the entire channel output and the literal conjugated prepared amplitude.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 16 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Channels.sourceState_alice` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Channels.sourceState_alice (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) : sandwichMap (eveBra (opticalCoherent x)) (sourceState n p N) = conditionalScalar n p x ^ 2 • N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x)))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/ConditionalSource.lean#L95-L103

import Definitions.hex_7a.hex_ff.Def_CVQKD_Channels_ConditionalSource
import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_73.hex_32.Def_CVQKD_Channels_SourceState
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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

theorem CVQKD.Channels.sourceState_alice (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceState n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by sorry
