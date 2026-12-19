-- Prove2me | Theorems.hex_d8.hex_0f.Thm_CVQKD_SecondSimplification_mixedPMDensity_integrable_traceLimit
-- name    : CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:38.10389+00:00
-- url     : https://prove2.me/theorems/d80fc182-b7e8-532c-88a9-ff41ff214ad1
-- title:
--   mixed PMDensity integrable trace Limit (SecondSimplification.SourcePM)
-- statement:
--   In the `CVQKD.SecondSimplification.SourcePM` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit`) establishes the formalized property **mixed PMDensity integrable trace Limit** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: Actual native prepare-and-measure consumers of the trace-norm source limit. The physical channel, preparation law, retained records and final output definitions are unchanged. The old source-series compatibility bridge is not used to derive the replacement source or native output identities.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 3, importing 10 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit (n : ℕ) (p : Parameter) (N : BlockChannel n E) : Integrable (mixedPMDensity n p N) (recordMeasure n)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourcePM.lean#L48-L51

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Actual native prepare-and-measure consumers of the trace-norm source
limit. The physical channel, preparation law, retained records and final output
definitions are unchanged. The old source-series compatibility bridge is not
used to derive the replacement source or native output identities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.SecondSimplification.mixedPMDensity_integrable_traceLimit (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    Integrable (mixedPMDensity n p N) (recordMeasure n) := by sorry
