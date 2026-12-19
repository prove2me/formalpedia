-- Prove2me | Theorems.hex_5a.hex_0b.Thm_CVQKD_HolevoScore_KernelProtocol_actualOutputMismatchMass_le
-- name    : CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:26.958798+00:00
-- url     : https://prove2.me/theorems/5a0b4766-e8cf-56be-97a1-5f850b5b687d
-- title:
--   actual Output Mismatch Mass le (HolevoScore.Kernel.Output)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.Output` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le`) establishes the formalized property **actual Output Mismatch Mass le** within the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates framework.
--
--   Module context: Literal finite classical outputs under the stipulated ideal authenticated delivery of the protocol messages. The accept flag and absent keys are explicit; the ideal retains the exact stage-specific abort transcript and Eve blocks. This is an output-state model, not an arbitrary interactive-resource theorem.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 3, importing 11 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p) (hash : F → RawTargets n → K) {w : Records n → HermitianTC E} (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) : P.actualOutputMismatchMass p hash w ≤ (2 : ℝ) ^ (-(r : ℤ))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Output.lean#L128-L134

import Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal finite classical outputs under the stipulated ideal authenticated
delivery of the protocol messages. The accept flag and absent keys are explicit;
the ideal retains the exact stage-specific abort transcript and Eve blocks.
This is an output-state model, not an arbitrary interactive-resource theorem. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K]

theorem CVQKD.HolevoScore.KernelProtocol.actualOutputMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) {w : Records n → HermitianTC E}
    (hi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    P.actualOutputMismatchMass p hash w ≤ (2 : ℝ) ^ (-(r : ℤ)) := by sorry
