-- Prove2me | Theorems.hex_a9.hex_7c.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_trace_eq
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.483435+00:00
-- url     : https://prove2.me/theorems/a97ccfaf-c058-54a5-9601-b9712aae4992
-- title:
--   map Density trace eq (Parallel.Reconciliation.PrehashSeeded)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashSeeded` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq`) establishes the following result: Exact output trace for any finite classical kernel, using the actual positive density integral and retaining its true continuous input measure.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq (K : FiniteClassicalKernel X J) {w : X → HermitianTC E} (hwi : Integrable w μ) (hwp : ∀ᵐ x ∂μ, Positive (w x)) : (∑ j, realTrace (K.mapDensity w μ j)) = ∫ x, (∑ j, K.weight j x) * realTrace (w x) ∂μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashSeeded.lean#L84-L105

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {μ : Measure X}
set_option linter.unusedSectionVars false

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq (K : FiniteClassicalKernel X J)
    {w : X → HermitianTC E} (hwi : Integrable w μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ j, realTrace (K.mapDensity w μ j)) =
      ∫ x, (∑ j, K.weight j x) * realTrace (w x) ∂μ := by sorry
