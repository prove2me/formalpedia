-- Prove2me | Theorems.hex_81.hex_82.Thm_GlobalTheory_SplitField_coordMap_injective
-- name    : GlobalTheory.SplitField.coordMap_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:52.121589+00:00
-- url     : https://prove2.me/theorems/8182c2d7-243e-5384-80f2-e35ec698499a
-- title:
--   Split Field: coord Map injective
-- statement:
--   The Split Field construction uses the coord Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInternalStableDecompositionDescendsToSubfi.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInternalStableDecompositionDescendsToSubfi.lean#L13-L17

import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInternalStableDecompositionDescendsToSubfi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.coordMap_injective {L E : Type} [Field L] [Field E] (f : L →+* E) (a : ℕ) :
    Function.Injective (coordMap f a) := by sorry
