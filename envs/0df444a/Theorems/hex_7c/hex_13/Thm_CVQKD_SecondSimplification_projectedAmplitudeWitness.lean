-- Prove2me | Theorems.hex_7c.hex_13.Thm_CVQKD_SecondSimplification_projectedAmplitudeWitness
-- name    : CVQKD.SecondSimplification.projectedAmplitudeWitness
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:24:20.502379+00:00
-- url     : https://prove2.me/theorems/7c1395b2-f012-546c-88bd-a9244d14726a
-- title:
--   projected Amplitude Witness (SecondSimplification.ProjectedWitness)
-- statement:
--   In the `CVQKD.SecondSimplification.ProjectedWitness` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.projectedAmplitudeWitness`) establishes the formalized property **projected Amplitude Witness** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: The globally mass-corrected amplitude witness enters recovery through actual canonical-copy projection. The reference loses exactly the projected mass; it is never completed with a fallback or normalised by parameter.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 5, importing 21 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.projectedAmplitudeWitness` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.projectedAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) : ∃ W : Records n → Hermit...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedWitness.lean#L21-L77

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.SecondSimplification.projectedAmplitudeWitness (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η ε b : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    {A : Set (Records n)} (hA : MeasurableSet A) (cert : AmplitudeCertificates n η A ε b)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ W : Records n → HermitianTC (ABFinite n K),
      Integrable W (recordMeasure n) ∧ (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
      (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
      (∫ z, ‖projectedCanonicalDensity n K A (ofPositive ρ hρ) z - W z‖ ∂recordMeasure n) ≤
        2 * Real.sqrt (deFinettiCoefficient n K η * ε) ∧
      (∀ᵐ y ∂(volume : Measure (Outcome n)), operator (∫ x, W (x,y) ∂volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator
          (finiteGaussianReference n cert.width (projectedReference n K cert) (normalizedMeasure n η) y)) := by sorry
