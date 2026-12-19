-- Prove2me | Theorems.hex_53.hex_fb.Thm_CVQKD_Batched_native_correctness
-- name    : CVQKD.Batched.native_correctness
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:45.629307+00:00
-- url     : https://prove2.me/theorems/53fbdd74-144a-508a-b58b-52dd139e1ff1
-- title:
--   native correctness (Batched.Properties)
-- statement:
--   In the `CVQKD.Batched.Properties` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Batched.native_correctness`) establishes the formalized property **native correctness** within the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds framework.
--
--   Module context: Positivity, input-trace preservation, native normalisation and correctness for the complete v0.25 output. No accepted output is normalised.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 5, importing 9 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Batched.native_correctness` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Batched.native_correctness (sourceParameter : Parameter) (N : BlockChannel n E) (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) : outputMismatchMass P (nativeActualFlaggedState P sourceParameter N p hash) ≤ (2 : ℝ)^(-(r : ℤ))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Properties.lean#L83-L92

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector

noncomputable section
/-! Positivity, input-trace preservation, native normalisation and correctness
for the complete v0.25 output. No accepted output is normalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Purification CVQKD.Fock CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]
omit [Nonempty K]

theorem CVQKD.Batched.native_correctness (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) :
    outputMismatchMass P (nativeActualFlaggedState P sourceParameter N p hash) ≤
      (2 : ℝ)^(-(r : ℤ)) := by sorry
