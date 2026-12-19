-- Prove2me | Theorems.hex_6c.hex_de.Thm_CVQKD_V035_gaussianReference_total_trace_le_one
-- name    : CVQKD.V035.gaussianReference_total_trace_le_one
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:18.860248+00:00
-- url     : https://prove2.me/theorems/6cdeac41-b5aa-5942-b907-e18424dd037e
-- title:
--   gaussian Reference total trace le one (V035.ResourceReference)
-- statement:
--   In the `CVQKD.V035.ResourceReference` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.V035.gaussianReference_total_trace_le_one`) establishes the following result: The continuous reference is a subnormalised state, without postselection or a division by the passing probability or any reference mass.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 5 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.V035.gaussianReference_total_trace_le_one` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.V035.gaussianReference_total_trace_le_one (n : ℕ) {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) : (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) ≤ 1`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/ResourceReference.lean#L53-L67

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Exact mass of the continuous Gaussian--Eve reference.  The integration
is in the genuine Hermitian trace norm on arbitrary separable Eve; no finite
operator image, nonzero mass, or normalization of the fibers is assumed. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder Classical
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.SecondSimplification
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.V035.gaussianReference_total_trace_le_one (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∫ y, realTrace (gaussianEveReference n s σ μ y) ∂volume) ≤ 1 := by sorry
