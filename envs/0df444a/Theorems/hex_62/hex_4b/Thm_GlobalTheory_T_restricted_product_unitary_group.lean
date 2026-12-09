-- Prove2me | Theorems.hex_62.hex_4b.Thm_GlobalTheory_T_restricted_product_unitary_group
-- name    : GlobalTheory.T.restricted_product_unitary_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:28:18.724336+00:00
-- url     : https://prove2.me/theorems/624b2c31-88ea-586f-b099-d939fec2d494
-- title:
--   T: restricted product unitary group
-- statement:
--   The T construction uses the restricted product unitary group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedProductUnitaryGroupStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedProductUnitaryGroupStatement.lean#L12-L17

import Mathlib
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroup
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroupStatement
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_4e.hex_fe.Thm_GlobalTheory_ThK_ConeEuler_compArch_mem
import Theorems.hex_b4.hex_e2.Thm_GlobalTheory_ThK_ConeEuler_compAt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restricted_product_unitary_group : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n r s' : ℕ) (X : Spc F E n), B.IsGood σ → X.IsHerm σ B r s' → ∀ K : Subgroup (UA σ X.J), IsStab B K →
    GlobalTheory.RestrMeas.IsRestrGroup (X := UA σ X.J) (W := Unit) (V := Pl F)
      (fun _ => (compArch σ X.J).codRestrict (UAtSub σ X (evI F)) compArch_mem)
      (fun v => (compAt σ X.J v).codRestrict (UAtSub σ X (evFin F v)) (compAt_mem v))
      (fun v => K.subgroupOf (UAtSub σ X (evFin F v))) := by sorry
