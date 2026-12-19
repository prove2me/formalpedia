-- Prove2me | Theorems.hex_b8.hex_9f.Thm_CVQKD_Batched_nativeActualFlaggedState_eq
-- name    : CVQKD.Batched.nativeActualFlaggedState_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:46.745782+00:00
-- url     : https://prove2.me/theorems/b89feed0-59ce-5bcc-a436-ad9337d4ed7f
-- title:
--   native Actual Flagged State eq (Batched.Native)
-- statement:
--   In the `CVQKD.Batched.Native` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Batched.nativeActualFlaggedState_eq`) establishes the formalized property **native Actual Flagged State eq** within the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds framework.
--
--   Module context: Both keys and all abort transcripts in native preparation coordinates. The direct source transport is applied block by block to the exact v0.25 batched score-test kernels; it does not assume an output equivalence with a rectangle protocol.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 3, importing 15 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Batched.nativeActualFlaggedState_eq` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Batched.nativeActualFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E) (p : F → ℝ) (hash : F → RawTargets n → K) : nativeActualFlaggedState P sourceParameter N p hash = actualFlaggedKeyState P p hash (mixedPMDensity n sourceParameter N)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Native.lean#L48-L55

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Both keys and all abort transcripts in native preparation coordinates.
The direct source transport is applied block by block to the exact v0.25 batched score-test
kernels; it does not assume an output equivalence with a rectangle protocol. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Channels CVQKD.SecondSimplification CVQKD.Parallel.SourceReplacement CVQKD.Parallel.Reconciliation CVQKD.Security
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]
omit [SeparableSpace E]

theorem CVQKD.Batched.nativeActualFlaggedState_eq (sourceParameter : Parameter) (N : BlockChannel n E)
    (p : F → ℝ) (hash : F → RawTargets n → K) :
    nativeActualFlaggedState P sourceParameter N p hash =
      actualFlaggedKeyState P p hash (mixedPMDensity n sourceParameter N) := by sorry
