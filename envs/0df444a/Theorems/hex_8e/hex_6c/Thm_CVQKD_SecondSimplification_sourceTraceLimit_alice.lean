-- Prove2me | Theorems.hex_8e.hex_6c.Thm_CVQKD_SecondSimplification_sourceTraceLimit_alice
-- name    : CVQKD.SecondSimplification.sourceTraceLimit_alice
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:54.631646+00:00
-- url     : https://prove2.me/theorems/8e6c8b17-97fe-5e70-aeca-4ed6a0b2aac1
-- title:
--   source Trace Limit alice (SecondSimplification.SourceLimit)
-- statement:
--   In the `CVQKD.SecondSimplification.SourceLimit` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.sourceTraceLimit_alice`) establishes the formalized property **source Trace Limit alice** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: The actual finite-ancillary outputs define a positive trace-one limit in the genuine Hermitian trace norm. Only the source vector's squared-summable coefficients enter this construction and its conditional identity.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 13 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.sourceTraceLimit_alice` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.sourceTraceLimit_alice (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) : sandwichMap (eveBra (opticalCoherent x)) (sourceTraceLimit n p N) = conditionalScalar n p x ^ 2 • N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x)))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourceLimit.lean#L80-L86

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

theorem CVQKD.SecondSimplification.sourceTraceLimit_alice (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (x : Outcome n) :
    sandwichMap (eveBra (opticalCoherent x)) (sourceTraceLimit n p N) =
      conditionalScalar n p x ^ 2 •
        N.hermitian (rankOneHermitian (opticalCoherent (preparation n p x))) := by sorry
