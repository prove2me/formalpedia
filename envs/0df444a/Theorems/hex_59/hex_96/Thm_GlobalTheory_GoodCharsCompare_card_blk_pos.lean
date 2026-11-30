-- Prove2me | Theorems.hex_59.hex_96.Thm_GlobalTheory_GoodCharsCompare_card_blk_pos
-- name    : GlobalTheory.GoodCharsCompare.card_blk_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:17:18.768198+00:00
-- url     : https://prove2.me/theorems/5996a9b1-b8f4-4427-9071-965a4d6b18b6
-- title:
--   Good Chars Compare: card blk pos
-- statement:
--   The Good Chars Compare construction uses the card blk pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L270-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L270-L273

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.card_blk_pos {r : ℕ} {b : Fin r → ℕ} {c : ℕ} (hc : c ∈ Finset.univ.image b) :
    0 < Fintype.card {a : Fin r // b a = c} := by sorry
