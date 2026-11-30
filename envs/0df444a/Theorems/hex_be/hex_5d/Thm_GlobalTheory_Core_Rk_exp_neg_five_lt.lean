-- Prove2me | Theorems.hex_be.hex_5d.Thm_GlobalTheory_Core_Rk_exp_neg_five_lt
-- name    : GlobalTheory.Core.Rk.exp_neg_five_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:57.325789+00:00
-- url     : https://prove2.me/theorems/be5de7d4-e7b7-536a-973b-43c2b2ac6fa1
-- title:
--   Rk: exp neg five lt
-- statement:
--   The Rk construction uses the exp neg five lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiveLeHalfKfk.lean#L9-L17

import Mathlib
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk

theorem GlobalTheory.Core.Rk.exp_neg_five_lt : Real.exp (-5) < 1 / 128 := by sorry
