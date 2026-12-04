-- Prove2me | Theorems.hex_d8.hex_7b.Thm_GlobalTheory_LeviFactor_Model_neg_notMem_specialLinearPart_unitary_one_one
-- name    : GlobalTheory.LeviFactor.Model.neg_notMem_specialLinearPart_unitary_one_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:41:22.92084+00:00
-- url     : https://prove2.me/theorems/d87bb5bd-d831-5c7f-be60-e75542cc34ee
-- title:
--   Model: neg not Mem special Linear Part unitary one one
-- statement:
--   The Model construction uses the neg not Mem special Linear Part unitary one one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L77-L85

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.LeviFactor.Model.neg_notMem_specialLinearPart_unitary_one_one : neg e2 ∉ slPart e2 W2 := by sorry
