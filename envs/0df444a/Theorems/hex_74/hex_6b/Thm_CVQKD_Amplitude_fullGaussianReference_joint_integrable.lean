-- Prove2me | Theorems.hex_74.hex_6b.Thm_CVQKD_Amplitude_fullGaussianReference_joint_integrable
-- name    : CVQKD.Amplitude.fullGaussianReference_joint_integrable
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:23.343611+00:00
-- url     : https://prove2.me/theorems/746baaa9-bc4d-5892-8a34-2e83117bb709
-- title:
--   full Gaussian Reference joint integrable (Amplitude.CanonicalLifting)
-- statement:
--   In the `CVQKD.Amplitude.CanonicalLifting` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.fullGaussianReference_joint_integrable`) establishes the formalized property **full Gaussian Reference joint integrable** within the Gaussian pointwise amplitude certificates and Gaussian-frame constructions framework.
--
--   Module context: Full-copy coherent synthesis for the actual canonical purification. The only generic interface is instantiated by actualAmplitudeCertificates; no trace-class completeness, mixture interpretation, or passing normalisation is used in this bridge.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 23 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.fullGaussianReference_joint_integrable` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.fullGaussianReference_joint_integrable (n : ℕ) {s : P → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ p ∂μ, 0 < s p) {σ : P → HermitianTC H} (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ p ∂μ, Positive (σ p)) (hσ1 : ∀ᵐ p ∂μ, realTrace (σ p) = 1) : Integrable (fun p : P × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1) (μ.prod volume)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/CanonicalLifting.lean#L37-L50

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Full-copy coherent synthesis for the actual canonical purification.
The only generic interface is instantiated by actualAmplitudeCertificates;
no trace-class completeness, mixture interpretation, or passing normalisation
is used in this bridge. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration
variable {P H : Type*} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Amplitude.fullGaussianReference_joint_integrable (n : ℕ) {s : P → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ p ∂μ, 0 < s p) {σ : P → HermitianTC H}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ p ∂μ, Positive (σ p))
    (hσ1 : ∀ᵐ p ∂μ, realTrace (σ p) = 1) :
    Integrable (fun p : P × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by sorry
