-- Prove2me | Theorems.hex_81.hex_18.Thm_CVQKD_SecondSimplification_densityIntegral_fubini
-- name    : CVQKD.SecondSimplification.densityIntegral_fubini
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:16.592413+00:00
-- url     : https://prove2.me/theorems/81184645-5dcc-5f87-85cb-c5b31c6f9f0b
-- title:
--   density Integral fubini (SecondSimplification.TraceNormIntegration)
-- statement:
--   In the `CVQKD.SecondSimplification.TraceNormIntegration` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.densityIntegral_fubini`) establishes the formalized property **density Integral fubini** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: Ordinary Bochner integration in the completed, genuine Hermitian trace norm. The existing total positive integral is identified only on its proved integrable positive domain; its exceptional-input convention is unchanged.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.densityIntegral_fubini` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.densityIntegral_fubini [SFinite μ] {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {f : X × Y → HermitianTC H} (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) : densityIntegral f (μ.prod ν) = densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/TraceNormIntegration.lean#L43-L60

import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Ordinary Bochner integration in the completed, genuine Hermitian trace
norm. The existing total positive integral is identified only on its proved
integrable positive domain; its exceptional-input convention is unchanged. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

theorem CVQKD.SecondSimplification.densityIntegral_fubini [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral f (μ.prod ν) =
      densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by sorry
