-- Prove2me | Theorems.hex_a1.hex_04.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_eq_leakedOutput
-- name    : CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:14.985195+00:00
-- url     : https://prove2.me/theorems/a1043598-0a79-55c9-afcf-53188aca3c75
-- title:
--   good Kernel eq leaked Output (HolevoScore.Kernel.Prehash)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.Prehash` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput`) establishes the following result: Exact identification of the concrete good kernel with selection of the full continuous soft extension. X and Y remain present until this integral.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 19 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (z : RawTargets n) (c : Announcement n q) (f : F) (msg : P.LeakedMessage) : P.goodKernel.mapDensity w (recordMeasure n) (z,c,f,msg) = leakedOutput P.seedProbability P.goodSelection (softDensity n P.divisible q w) (recordMeasure n)...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Prehash.lean#L61-L93

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual good accepted pre-hashing witness: one full-record kernel is
used for the real state and witness, while its operator bound follows from the
literal soft reference law and finite syndrome/tag leakage. No hashing theorem
or secrecy-distance composition is included. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.HolevoScore.KernelProtocol.goodKernel_eq_leakedOutput
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (z : RawTargets n) (c : Announcement n q) (f : F) (msg : P.LeakedMessage) :
    P.goodKernel.mapDensity w (recordMeasure n) (z,c,f,msg) =
      leakedOutput P.seedProbability P.goodSelection
        (softDensity n P.divisible q w) (recordMeasure n) z c f msg := by sorry
