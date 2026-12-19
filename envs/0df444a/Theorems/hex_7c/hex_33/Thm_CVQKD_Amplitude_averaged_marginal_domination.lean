-- Prove2me | Theorems.hex_7c.hex_33.Thm_CVQKD_Amplitude_averaged_marginal_domination
-- name    : CVQKD.Amplitude.averaged_marginal_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:01.480152+00:00
-- url     : https://prove2.me/theorems/7c3399ed-337a-5cab-a51e-5831fbf3eaab
-- title:
--   averaged marginal domination (Amplitude.Marginal)
-- statement:
--   In the `CVQKD.Amplitude.Marginal` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.averaged_marginal_domination`) establishes the following result: A pointwise coherent order bound and each component's actual marginal cap yield the full-copy marginal cap, with the same two scalar factors.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 9 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.averaged_marginal_domination` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.averaged_marginal_domination {W : X × Y → HermitianTC H} {f : P × (X × Y) → HermitianTC H} {r : P × Y → HermitianTC H} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hW : Integrable W (ν.prod κ)) (hWp : ∀ᵐ z ∂ν.prod κ, Positive (W z)) (hf : Integrable f (μ.prod (ν.prod κ))) (hfp : ∀ᵐ z ∂μ.prod (ν.prod κ), Positive (f z)) (hr : Integrable r (μ.prod κ)) (hrp : ∀ᵐ z ∂μ.prod κ, Positive (r z)) (hpoint : ...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Marginal.lean#L59-L112

import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference

noncomputable section
/-! Full-copy positive marginal integration for coherent lifting. All
integrals in the noncomplete trace-class subtype use the established positive
density integral; ambient operator representatives justify product order. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry ContinuousLinearMap
variable {P X Y H : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
variable [SFinite μ] [SFinite ν] [SFinite κ]

theorem CVQKD.Amplitude.averaged_marginal_domination {W : X × Y → HermitianTC H}
    {f : P × (X × Y) → HermitianTC H} {r : P × Y → HermitianTC H} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hW : Integrable W (ν.prod κ)) (hWp : ∀ᵐ z ∂ν.prod κ, Positive (W z))
    (hf : Integrable f (μ.prod (ν.prod κ)))
    (hfp : ∀ᵐ z ∂μ.prod (ν.prod κ), Positive (f z))
    (hr : Integrable r (μ.prod κ)) (hrp : ∀ᵐ z ∂μ.prod κ, Positive (r z))
    (hpoint : ∀ᵐ z ∂ν.prod κ, operator (W z) ≤
      c • operator (densityIntegral (fun p => f (p,z)) μ))
    (hcomp : ∀ᵐ p ∂μ, ∀ᵐ y ∂κ,
      operator (densityIntegral (fun x => f (p,(x,y))) ν) ≤ d • operator (r (p,y))) :
    ∀ᵐ y ∂κ, operator (densityIntegral (fun x => W (x,y)) ν) ≤
      (c*d) • operator (densityIntegral (fun p => r (p,y)) μ) := by sorry
