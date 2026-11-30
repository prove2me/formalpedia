-- Prove2me | Theorems.hex_c4.hex_dc.Thm_GlobalTheory_CardGLQuot_card_GL_eq_card_isUnit
-- name    : GlobalTheory.CardGLQuot.card_GL_eq_card_isUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T22:21:18.755859+00:00
-- url     : https://prove2.me/theorems/c4dcdf7c-a833-40ec-a43c-266e473049f4
-- title:
--   Card GLQuot: card GL eq card is Unit
-- statement:
--   The Card GLQuot construction uses the card GL eq card is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardGLRingOfIntegersQuotientProdFactors.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardGLRingOfIntegersQuotientProdFactors.lean#L41-L48

import Mathlib
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UniqueFactorizationMonoid GlobalTheory.StdLoc
noncomputable section
open GlobalTheory GlobalTheory.CardGLQuot
open Classical

theorem GlobalTheory.CardGLQuot.card_GL_eq_card_isUnit (S : Type) [CommRing S] [Fintype S] (n : ℕ) :
    Nat.card (GL (Fin n) S) =
      (Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) S => IsUnit A)).card := by sorry
