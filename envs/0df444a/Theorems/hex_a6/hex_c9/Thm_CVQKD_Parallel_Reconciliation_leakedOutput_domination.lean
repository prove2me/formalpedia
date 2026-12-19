-- Prove2me | Theorems.hex_a6.hex_c9.Thm_CVQKD_Parallel_Reconciliation_leakedOutput_domination
-- name    : CVQKD.Parallel.Reconciliation.leakedOutput_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:28.753004+00:00
-- url     : https://prove2.me/theorems/a6c936ee-d8af-5062-b063-51494879ba6d
-- title:
--   leaked Output domination (Parallel.Reconciliation.PrehashLeakage)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashLeakage` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.leakedOutput_domination`) establishes the following result: Finite leakage and arbitrary further selection preserve domination. The premise is solely the old marginal bound before the new messages and selection. No equality of real and witness Alice marginals is required.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.leakedOutput_domination` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.leakedOutput_domination (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (a : Z → C → F → M → X → ℝ) (ha : ∀ z c f m, AEStronglyMeasurable (a z c f m) μ) (ha0 : ∀ z c f m, ∀ᵐ x ∂μ, 0 ≤ a z c f m x) (ha1 : ∀ z c f m, ∀ᵐ x ∂μ, a z c f m x ≤ 1) (w : Z → C → X → HermitianTC E) (hwi : ∀ z c, Integrable (w z c) μ) (hwp : ∀ z c, ∀ᵐ x ∂μ, Positive (w z c x)) (σ : C → HermitianTC E) (b : ℝ) (hdom : ∀ z...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashLeakage.lean#L54-L81

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Finite transcript leakage from an actual continuous honest extension.
The entire old public record `C`, independent seed `F`, and data-dependent
message `M` are retained. The seed law is included in the normalized reference;
only the message alphabet is charged. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Z C F M E : Type*} [MeasurableSpace X]
  [Fintype C] [Fintype F] [Fintype M] [Nonempty M]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem CVQKD.Parallel.Reconciliation.leakedOutput_domination
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (a : Z → C → F → M → X → ℝ)
    (ha : ∀ z c f m, AEStronglyMeasurable (a z c f m) μ)
    (ha0 : ∀ z c f m, ∀ᵐ x ∂μ, 0 ≤ a z c f m x)
    (ha1 : ∀ z c f m, ∀ᵐ x ∂μ, a z c f m x ≤ 1)
    (w : Z → C → X → HermitianTC E)
    (hwi : ∀ z c, Integrable (w z c) μ)
    (hwp : ∀ z c, ∀ᵐ x ∂μ, Positive (w z c x))
    (σ : C → HermitianTC E) (b : ℝ)
    (hdom : ∀ z c, operator (densityIntegral (w z c) μ) ≤ b • operator (σ c))
    (z : Z) (c : C) (f : F) (m : M) :
    operator (leakedOutput p a w μ z c f m) ≤
      (b * Fintype.card M) • operator (leakedReference p σ c f m) := by sorry
