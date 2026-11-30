-- Prove2me | Theorems.hex_79.hex_00.Thm_GlobalTheory_GramPlacesCS_gram_eq
-- name    : GlobalTheory.GramPlacesCS.gram_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:18.58924+00:00
-- url     : https://prove2.me/theorems/7900d0bc-1d81-493f-adfd-915bb289fa26
-- title:
--   Gram Places CS: gram eq
-- statement:
--   The Gram Places CS construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L47-L52

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdNormGramRLeProdGramDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
open GlobalTheory.GramPlacesCS
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.GramPlacesCS.gram_eq (K0 : Subfield K) {n j : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : IsRatHerm K0 G X)
    (e : Fin j → Fin n → K) (v : InfinitePlace K) :
    gram X v e =
      (StepBAux.fmat v.embedding e)ᴴ * G.map v.embedding * StepBAux.fmat v.embedding e := by sorry
