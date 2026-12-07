-- Prove2me | Theorems.hex_80.hex_a2.Thm_GlobalTheory_T_idele_restricted_product_haar
-- name    : GlobalTheory.T.idele_restricted_product_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:04.665631+00:00
-- url     : https://prove2.me/theorems/80a2bda4-52f8-5716-8bb3-d0d3ae7dfbbc
-- title:
--   T: idele restricted product haar
-- statement:
--   The T construction uses the idele restricted product haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleRestrictedProductHaarStatement.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleRestrictedProductHaarStatement.lean#L15-L33

import Mathlib
import Definitions.hex_90.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductHaar
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductHaarStatement
import Theorems.hex_5b.hex_35.Thm_GlobalTheory_ThK_ConeEuler_unitArch_mem
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ThK_ConeEuler_unitAt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idele_restricted_product_haar : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (μI : Measure (idelesAt E (evI F))), μI.IsHaarMeasure →
    ∀ (μv : ∀ v : Pl F, Measure (idelesAt E (evFin F v))), (∀ v, IsNormE E v (μv v)) →
    ∀ (ν : Measure (AE F E)ˣ), GlobalTheory.RestrMeas.IsCylProd (W := Unit) (V := Pl F)
        (fun _ l => (⟨unitArch F E l, unitArch_mem l⟩ : idelesAt E (evI F)))
        (fun v l => (⟨unitAt E v l, unitAt_mem v l⟩ : idelesAt E (evFin F v)))
        (fun v => {l : idelesAt E (evFin F v) | l.1 ∈ unitsAt E v}) (fun _ => μI) μv ν →
    ∀ (T : Finset (Pl F)) (h : (AE F E)ˣ → ℂ) (q g : Pl F → (AE F E)ˣ → ℂ),
      Integrable (fun l : idelesAt E (evI F) => h l.1) μI →
      (∀ v ∈ T, Integrable (fun l : idelesAt E (evFin F v) => q v l.1) (μv v)) →
      (∀ᶠ v in cofinite, ∀ l ∈ unitsAt E v, g v l = 1) →
      (∀ v ∉ T, Integrable (fun l : idelesAt E (evFin F v) => g v l.1) (μv v)) →
      Summable (fun v : {v : Pl F // v ∉ T} => ∫ l : idelesAt E (evFin F v.1), ‖g v.1 l.1‖ ∂(μv v.1) - 1) →
      Integrable (fun l => h (unitArch F E l) * (∏ v ∈ T, q v (unitAt E v l)) *
          ∏ᶠ (v : Pl F) (_ : v ∉ T), g v (unitAt E v l)) ν ∧
      ∫ l, h (unitArch F E l) * (∏ v ∈ T, q v (unitAt E v l)) * ∏ᶠ (v : Pl F) (_ : v ∉ T), g v (unitAt E v l) ∂ν =
        (∫ l : idelesAt E (evI F), h l.1 ∂μI) * (∏ v ∈ T, ∫ l : idelesAt E (evFin F v), q v l.1 ∂(μv v)) *
          ∏' v : {v : Pl F // v ∉ T}, ∫ l : idelesAt E (evFin F v.1), g v.1 l.1 ∂(μv v.1) := by sorry
