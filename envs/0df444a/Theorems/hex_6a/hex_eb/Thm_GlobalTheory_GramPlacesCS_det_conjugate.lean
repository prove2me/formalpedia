-- Prove2me | Theorems.hex_6a.hex_eb.Thm_GlobalTheory_GramPlacesCS_det_conjugate
-- name    : GlobalTheory.GramPlacesCS.det_conjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:15.989879+00:00
-- url     : https://prove2.me/theorems/6aeb4952-6da2-5f06-b4d5-b1c19315a211
-- title:
--   Gram Places CS: det conjugate
-- statement:
--   The Gram Places CS construction uses the det conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ProdNormGramRLeProdGramDet.lean#L34-L45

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
omit [NumberField K] [StarRing K]

theorem GlobalTheory.GramPlacesCS.det_conjugate {n j : ℕ} (G : Matrix (Fin n) (Fin n) K) (e : Fin j → Fin n → K)
    (φ : K →+* ℂ) :
    ((StepBAux.fmat (ComplexEmbedding.conjugate φ) e)ᴴ * G.map (ComplexEmbedding.conjugate φ) *
        StepBAux.fmat (ComplexEmbedding.conjugate φ) e).det =
      starRingEnd ℂ (((StepBAux.fmat φ e)ᴴ * G.map φ * StepBAux.fmat φ e).det) := by sorry
