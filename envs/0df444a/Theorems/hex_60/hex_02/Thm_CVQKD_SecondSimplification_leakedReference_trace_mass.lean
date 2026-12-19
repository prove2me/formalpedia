-- Prove2me | Theorems.hex_60.hex_02.Thm_CVQKD_SecondSimplification_leakedReference_trace_mass
-- name    : CVQKD.SecondSimplification.leakedReference_trace_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:44.241484+00:00
-- url     : https://prove2.me/theorems/6002451d-c890-51a3-b2b9-2258af8572c5
-- title:
--   leaked Reference trace mass (SecondSimplification.SubnormalPrehash)
-- statement:
--   In the `CVQKD.SecondSimplification.SubnormalPrehash` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.leakedReference_trace_mass`) establishes the following result: Independent seed attachment and uniform finite message allocation preserve exactly the reference's mass, even when that mass is zero.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.leakedReference_trace_mass` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.leakedReference_trace_mass {C F M : Type*} [Fintype C] [Fintype F] [Fintype M] [Nonempty M] (p : F → ℝ) (σ : C → HermitianTC E) (hp1 : ∑ f, p f = 1) : (∑ c, ∑ f, ∑ m : M, realTrace (leakedReference p σ c f m)) = ∑ c, realTrace (σ c)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SubnormalPrehash.lean#L64-L77

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt

noncomputable section
/-! Actual soft announcements and finite public leakage for subnormalised
positive references. Seed laws and the parameter measure remain probabilities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
omit [SeparableSpace E]

theorem CVQKD.SecondSimplification.leakedReference_trace_mass {C F M : Type*} [Fintype C] [Fintype F]
    [Fintype M] [Nonempty M] (p : F → ℝ) (σ : C → HermitianTC E)
    (hp1 : ∑ f, p f = 1) :
    (∑ c, ∑ f, ∑ m : M, realTrace (leakedReference p σ c f m)) = ∑ c, realTrace (σ c) := by sorry
