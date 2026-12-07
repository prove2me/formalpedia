-- Prove2me | Theorems.hex_ad.hex_3c.Thm_GlobalTheory_TowU_FourWeyl_adelicHaar_piSigma_eq_const_mul_selfDual
-- name    : GlobalTheory.TowU.FourWeyl.adelicHaar_piSigma_eq_const_mul_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:44.518148+00:00
-- url     : https://prove2.me/theorems/ad3cb99a-28b3-5acb-a4a5-905bd7a36eb2
-- title:
--   Four Weyl: adelic Haar pi Sigma eq const mul self Dual
-- statement:
--   The Four Weyl construction uses the adelic Haar pi Sigma eq const mul self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierRealisesWeylElement.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierRealisesWeylElement.lean#L20-L38

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.TowU.FourWeyl.adelicHaar_piSigma_eq_const_mul_selfDual (m : MeasurableSpace (κ → AdeleRing (𝓞 F) F))
    (hm : m = @MeasurableSpace.pi κ _ fun _ => measurableSpace_adeleRing F)
    (μ : @Measure (κ → AdeleRing (𝓞 F) F) m) (hμ : @Measure.IsAddHaarMeasure _ _ _ m μ) :
    ∃ k : ℝ≥0, k ≠ 0 ∧ (∀ f : (κ → AdeleRing (𝓞 F) F) → ℂ, ∫ x, f x ∂μ = (k : ℂ) * ∫ x, f x ∂(adeleMeasurePi F)) ∧
      ∀ g : (κ → AdeleRing (𝓞 F) F) → ℝ≥0∞, ∫⁻ x, g x ∂μ = k * ∫⁻ x, g x ∂(adeleMeasurePi F) := by sorry
