-- Prove2me | Theorems.hex_91.hex_e5.Thm_GlobalTheory_CompanionTheory_SW_EulerInt_integral_box
-- name    : GlobalTheory.CompanionTheory.SW.EulerInt.integral_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:44:31.715956+00:00
-- url     : https://prove2.me/theorems/91e5fa3d-0d2a-596b-9a1b-3d793bfde5cb
-- title:
--   Euler Int: integral box
-- statement:
--   The Euler Int construction uses the integral box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/EulerProductLocallyFinite.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/EulerProductLocallyFinite.lean#L34-L57

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_f1.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductLocallyFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerInt

theorem GlobalTheory.CompanionTheory.SW.EulerInt.integral_box {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    (I : Measure X) (μ₀ : Measure Y) (μ : ∀ i, Measure (Z i)) [SigmaFinite μ₀]
    [∀ i, SigmaFinite (μ i)] (c : ℝ≥0) (P : X → Y × ∀ i, Z i) (hP : Measurable P)
    (h : ∀ (A : Set Y) (B : ∀ i, Set (Z i)), MeasurableSet A → (∀ i, MeasurableSet (B i)) →
      I (P ⁻¹' (A ×ˢ Set.univ.pi B)) = (c : ℝ≥0∞) * (μ₀ A * ∏ i, μ i (B i)))
    (f₀ : Y → ℂ) (f : ∀ i, Z i → ℂ) (hf₀ : Integrable f₀ μ₀) (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x => f₀ (P x).1 * ∏ i, f i ((P x).2 i)) I ∧
      ∫ x, f₀ (P x).1 * ∏ i, f i ((P x).2 i) ∂I =
        (c : ℂ) * ((∫ y, f₀ y ∂μ₀) * ∏ i, ∫ z, f i z ∂(μ i)) := by sorry
