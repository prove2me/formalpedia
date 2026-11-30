-- Prove2me | Theorems.hex_c9.hex_bf.Thm_GlobalTheory_T_det_tensor_equiv_levi_character
-- name    : GlobalTheory.T.det_tensor_equiv_levi_character
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:39.674366+00:00
-- url     : https://prove2.me/theorems/c9bf0e49-f51f-5675-9b2f-28d3ca073f6b
-- title:
--   T: det tensor equiv levi character
-- statement:
--   The T construction uses the det tensor equiv levi character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetTensorEquivLeviCharacterStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetTensorEquivLeviCharacterStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacter
import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_64.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_tensor_equiv_levi_character : ∀ (R β : Type) [CommRing R] [Fintype β] (c : β → Type) [∀ j, Fintype (c j)] [∀ j, DecidableEq (c j)] (χ : β → Rˣ →* ℂˣ), Nonempty ((piTensor fun j => detRep (c j) (χ j)).Equiv (ofChar (leviChar c χ))) := by sorry
