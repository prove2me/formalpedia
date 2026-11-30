-- Prove2me | Theorems.hex_5f.hex_9f.Thm_GlobalTheory_CuspidalIdempotentCharacters_genericMultOne_iff
-- name    : GlobalTheory.CuspidalIdempotentCharacters.genericMultOne_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:18.549646+00:00
-- url     : https://prove2.me/theorems/5f9fffce-a770-561f-adb8-fffd55c0af8f
-- title:
--   Cuspidal Idempotent Characters: generic Mult One iff
-- statement:
--   The Cuspidal Idempotent Characters construction uses the generic Mult One iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L27-L33

import Mathlib
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspidalIdempotentCharacters
open Formalism.L2.DIV GlobalTheory.FinGL NumberField

theorem GlobalTheory.CuspidalIdempotentCharacters.genericMultOne_iff : GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.GenericMultOne ↔ GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.OneWhittakerVector := by sorry
