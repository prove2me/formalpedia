-- Prove2me | Theorems.hex_ac.hex_29.Thm_GlobalTheory_UnipConj_MulLaw_fA_gram
-- name    : GlobalTheory.UnipConj.MulLaw.fA_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:52.325032+00:00
-- url     : https://prove2.me/theorems/ac293d50-76ea-5981-b391-f5838043f5d5
-- title:
--   Mul Law: f A gram
-- statement:
--   The Mul Law construction uses the f A gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L32-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoACoCMul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipConj GlobalTheory.UnipConj.MulLaw
open Matrix GlobalTheory.ThK.UnipDom GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipConj.MulLaw.fA_gram (σ : E →ₐ[F] E) {b : ℕ} (J : Matrix (Fin (b + 2)) (Fin (b + 2)) E) (J₁ : Matrix (Fin b) (Fin b) E)
    (P : Matrix (Fin (b + 2)) (Fin b ⊕ Fin 2) (AE F E))
    (hK : Pᵀ * incM F J * P.map (cA σ) = fromBlocks (incM F J₁) 0 0 swap2) (u u' : Fin b ⊕ Fin 2 → AE F E) :
    fA σ J (P *ᵥ u) (P *ᵥ u') = (fun i => u (Sum.inl i)) ⬝ᵥ (incM F J₁ *ᵥ fun i => cA σ (u' (Sum.inl i))) +
      u (Sum.inr 0) * cA σ (u' (Sum.inr 1)) + u (Sum.inr 1) * cA σ (u' (Sum.inr 0)) := by sorry
