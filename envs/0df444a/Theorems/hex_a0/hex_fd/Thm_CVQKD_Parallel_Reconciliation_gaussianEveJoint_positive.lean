-- Prove2me | Theorems.hex_a0.hex_fd.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_positive
-- name    : CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:28.668712+00:00
-- url     : https://prove2.me/theorems/a0fd2979-4924-520e-9a4f-fa12cb3797cd
-- title:
--   gaussian Eve Joint positive (Parallel.Reconciliation.PrehashReference)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashReference` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive`) establishes the formalized property **gaussian Eve Joint positive** within the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing framework.
--
--   Module context: The finite public reference is constructed from its actual Gaussian cell masses and arbitrary separable Eve fibers. Full joint integrability, both positive Fubini interchanges, and normalization are derived here.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive (n : ℕ) {s : L → ℝ} (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E} (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) : ∀ᵐ p : L × Outcome n ∂μ.prod volume, Positive (gaussianDensity n (s p.1) p.2 • σ p.1)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashReference.lean#L48-L56

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_ce.hex_58.Def_CVQKD_Parallel_Reconciliation_PrehashTransport
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem CVQKD.Parallel.Reconciliation.gaussianEveJoint_positive (n : ℕ) {s : L → ℝ}
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) :
    ∀ᵐ p : L × Outcome n ∂μ.prod volume,
      Positive (gaussianDensity n (s p.1) p.2 • σ p.1) := by sorry
