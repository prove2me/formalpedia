-- Prove2me | Theorems.hex_ac.hex_c6.Thm_GlobalTheory_LowestTypeDrop_card_inl
-- name    : GlobalTheory.LowestTypeDrop.card_inl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:05.551509+00:00
-- url     : https://prove2.me/theorems/acc62080-df97-53b5-954a-3213895b4fd0
-- title:
--   Lowest Type Drop: card inl
-- statement:
--   The Lowest Type Drop construction uses the card inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L22-L26

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.card_inl (L : List ℚ) {q : ℕ} (P : Ix L.length q → Prop) [DecidablePred P] (Q : ℚ → Prop)
    [DecidablePred Q] (h1 : ∀ j, P (.inl j) ↔ Q (L.getD j 0)) (h2 : ∀ j, ¬ P (.inr j)) :
    (Finset.univ.filter P).card = L.countP (fun e => decide (Q e)) := by sorry
