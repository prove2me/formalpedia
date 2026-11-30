-- Prove2me | Theorems.hex_9f.hex_04.Thm_GlobalTheory_SnMass_Push_lintegral_comp_prod
-- name    : GlobalTheory.SnMass.Push.lintegral_comp_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:17.056568+00:00
-- url     : https://prove2.me/theorems/9f04e189-e0b0-5397-9769-e86f21ee167e
-- title:
--   Push: lintegral comp prod
-- statement:
--   The Push construction uses the lintegral comp prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L78-L89

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Push

theorem GlobalTheory.SnMass.Push.lintegral_comp_prod {ι : Type} [Fintype ι] {X : ι → Type} {mX : ∀ i, MeasurableSpace (X i)}
    {μ : (i : ι) → Measure (X i)} [∀ i, SigmaFinite (μ i)] {G : Type} [MeasurableSpace G] (α : Measure G)
    (ρ : G → ∀ i, X i) (hρ : Measurable ρ)
    (h : ∀ B : ∀ i, Set (X i), (∀ i, MeasurableSet (B i)) → α (ρ ⁻¹' Set.pi Set.univ B) = ∏ i, μ i (B i))
    (f : (i : ι) → X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun g => ∏ i, f i (ρ g i)) ∧ ∫⁻ g, ∏ i, f i (ρ g i) ∂α = ∏ i, ∫⁻ x, f i x ∂(μ i) := by sorry
