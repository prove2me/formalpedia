-- Prove2me | Theorems.hex_d8.hex_26.Thm_GlobalTheory_ThK_AdaptEv_prodVac_indicator
-- name    : GlobalTheory.ThK.AdaptEv.prodVac_indicator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:07:53.315387+00:00
-- url     : https://prove2.me/theorems/d82639c8-b0f9-5ada-93c9-1617f6857ee6
-- title:
--   Adapt Ev: prod Vac indicator
-- statement:
--   The Adapt Ev construction uses the prod Vac indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixExtendByZeroAdd.lean#L60-L80

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.prodVac_indicator {κ ι κ₁ R : Type} (eq : κ ≃ ι ⊕ κ₁) (S : Set R) :
    prodVac eq (Set.indicator {x : ι → R | ∀ i, x i ∈ S} 1) (Set.indicator {x : κ₁ → R | ∀ i, x i ∈ S} 1) =
      Set.indicator {x : κ → R | ∀ k, x k ∈ S} 1 := by sorry
