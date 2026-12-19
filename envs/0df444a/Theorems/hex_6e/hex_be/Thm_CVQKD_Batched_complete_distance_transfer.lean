-- Prove2me | Theorems.hex_6e.hex_be.Thm_CVQKD_Batched_complete_distance_transfer
-- name    : CVQKD.Batched.complete_distance_transfer
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:28.189651+00:00
-- url     : https://prove2.me/theorems/6ebe88a6-ba9f-5668-a3be-7bc02b775880
-- title:
--   complete distance transfer (Batched.Output)
-- statement:
--   In the `CVQKD.Batched.Output` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Batched.complete_distance_transfer`) establishes the following result: The complete states differ between protocols, but each cancels its OWN abort blocks. Their distinguishing norms therefore agree exactly.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 14 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Batched.complete_distance_transfer` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Batched.complete_distance_transfer (p : F → ℝ) (hash : F → RawTargets n → K) (w : Records n → HermitianTC E) : ‖actualFlaggedKeyState P p hash w - idealFlaggedKeyState P p hash w‖ = ‖P.actualFlaggedKeyState p hash w - P.idealFlaggedKeyState p hash w‖`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Output.lean#L138-L146

import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Both actual final keys, the v0.25 transcripts, and arbitrary Eve.
Accepted operator states transport exactly; the newly constructed abort blocks
cancel only against the new ideal output. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]
omit [SeparableSpace E]

theorem CVQKD.Batched.complete_distance_transfer (p : F → ℝ) (hash : F → RawTargets n → K)
    (w : Records n → HermitianTC E) :
    ‖actualFlaggedKeyState P p hash w - idealFlaggedKeyState P p hash w‖ =
      ‖P.actualFlaggedKeyState p hash w - P.idealFlaggedKeyState p hash w‖ := by sorry
