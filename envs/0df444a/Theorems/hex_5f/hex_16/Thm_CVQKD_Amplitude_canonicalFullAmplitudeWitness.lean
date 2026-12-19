-- Prove2me | Theorems.hex_5f.hex_16.Thm_CVQKD_Amplitude_canonicalFullAmplitudeWitness
-- name    : CVQKD.Amplitude.canonicalFullAmplitudeWitness
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:22:37.989511+00:00
-- url     : https://prove2.me/theorems/5f167c4f-c829-5b45-a8d5-49a9a990aba3
-- title:
--   canonical Full Amplitude Witness (Amplitude.CanonicalLifting)
-- statement:
--   In the `CVQKD.Amplitude.CanonicalLifting` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.canonicalFullAmplitudeWitness`) establishes the following result: Full canonical-copy witness, before extending the finite recovery channel. The true accepted field and its mass are never rescaled.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 4, importing 31 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.canonicalFullAmplitudeWitness` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.canonicalFullAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) : ∃ W : Records n → HermitianTC (...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/CanonicalLifting.lean#L68-L141

import Definitions.hex_78.hex_08.Def_CVQKD_Amplitude_CanonicalLifting
import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Amplitude.canonicalFullAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (CanonicalCopy n),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧ (∀ z, z ∉ A → W z = 0) ∧
      Integrable (fun z => ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖)
        (recordMeasure n) ∧
      (∫ z, ‖acceptedDensity n A (canonicalInput n K (ofPositive ρ hρ)) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)),
        operator (densityIntegral (fun x => W (x,y)) volume) ≤
          (deFinettiCoefficient n K η * (2 : ℝ) ^ b) •
            operator (mixedReference n η cert.width cert.reference y)) := by sorry
