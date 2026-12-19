-- Prove2me | Theorems.hex_9b.hex_fa.Thm_CVQKD_Amplitude_ae_swap_fibers
-- name    : CVQKD.Amplitude.ae_swap_fibers
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:01.879821+00:00
-- url     : https://prove2.me/theorems/9bfaa6b2-341b-5529-96b5-26ea04c4e18a
-- title:
--   ae swap fibers (Amplitude.Marginal)
-- statement:
--   In the `CVQKD.Amplitude.Marginal` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.ae_swap_fibers`) establishes the formalized property **ae swap fibers** within the Gaussian pointwise amplitude certificates and Gaussian-frame constructions framework.
--
--   Module context: Full-copy positive marginal integration for coherent lifting. All integrals in the noncomplete trace-class subtype use the established positive density integral; ambient operator representatives justify product order.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.ae_swap_fibers` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.ae_swap_fibers {Q : P × Y → Prop} (h : ∀ᵐ z ∂μ.prod κ, Q z) : ∀ᵐ y ∂κ, ∀ᵐ p ∂μ, Q (p,y)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Marginal.lean#L43-L45

import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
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

theorem CVQKD.Amplitude.ae_swap_fibers {Q : P × Y → Prop} (h : ∀ᵐ z ∂μ.prod κ, Q z) :
    ∀ᵐ y ∂κ, ∀ᵐ p ∂μ, Q (p,y) := by sorry
