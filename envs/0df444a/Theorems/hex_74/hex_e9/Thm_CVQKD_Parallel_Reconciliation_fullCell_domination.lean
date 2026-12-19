-- Prove2me | Theorems.hex_74.hex_e9.Thm_CVQKD_Parallel_Reconciliation_fullCell_domination
-- name    : CVQKD.Parallel.Reconciliation.fullCell_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:29.276647+00:00
-- url     : https://prove2.me/theorems/74e9f7db-76fa-539b-bd6d-d9502ff656ca
-- title:
--   full Cell domination (Parallel.Reconciliation.PrehashTransport)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashTransport` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.fullCell_domination`) establishes the following result: A Bob-only bounded measurable transition transports the prior YE bound. The reference output is constructed as its actual positive density integral; no desired output domination is a premise.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.fullCell_domination` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.fullCell_domination (k : Y → ℝ) (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1) {w : X × Y → HermitianTC E} (hwi : Integrable w (μ.prod ν)) (hwp : ∀ᵐ xy ∂μ.prod ν, Positive (w xy)) {R : Y → HermitianTC E} (hRi : Integrable R ν) (hRp : ∀ᵐ y ∂ν, Positive (R y)) (A : ℝ) (hdom : ∀ᵐ y ∂ν, operator (densityIntegral (fun x => w (x,y)) μ) ≤ A • operator (R y)) : operator...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashTransport.lean#L22-L59

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_ce.hex_58.Def_CVQKD_Parallel_Reconciliation_PrehashTransport
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Transport of a YE marginal domination through a measurable scalar cell,
starting from the explicit full XYE witness. Neither Alice's marginal nor her
correlations with the witness are prescribed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Parallel.Reconciliation.fullCell_domination (k : Y → ℝ) (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1)
    {w : X × Y → HermitianTC E} (hwi : Integrable w (μ.prod ν))
    (hwp : ∀ᵐ xy ∂μ.prod ν, Positive (w xy))
    {R : Y → HermitianTC E} (hRi : Integrable R ν)
    (hRp : ∀ᵐ y ∂ν, Positive (R y)) (A : ℝ)
    (hdom : ∀ᵐ y ∂ν, operator (densityIntegral (fun x => w (x,y)) μ) ≤
      A • operator (R y)) :
    operator (fullCell k w μ ν) ≤
      A • operator (densityIntegral (selectedDensity k R) ν) := by sorry
