-- Prove2me | Theorems.hex_d7.hex_f3.Thm_GlobalTheory_DivVal_exists_valuation_centre
-- name    : GlobalTheory.DivVal.exists_valuation_centre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:12:18.858408+00:00
-- url     : https://prove2.me/theorems/d7f3831a-d2b1-5ff5-a0f4-d3265f044cff
-- title:
--   Div Val: exists valuation centre
-- statement:
--   The Div Val construction uses the exists valuation centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiscreteValuationCentredCompleteNormal.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiscreteValuationCentredCompleteNormal.lean#L8-L34

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Definitions.hex_a7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteValuationCentredCompleteNormal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DivVal

theorem GlobalTheory.DivVal.exists_valuation_centre (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (hV : IsCN V) :
    ∃ ν : Valuation (FractionRing V) (WithZero (Multiplicative ℤ)),
      (∀ v : V, ν (algebraMap V (FractionRing V) v) ≤ 1) ∧
        ∀ v ∈ maximalIdeal V, ν (algebraMap V (FractionRing V) v) < 1 := by sorry
