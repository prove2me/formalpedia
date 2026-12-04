-- Prove2me | Theorems.hex_bb.hex_9c.Thm_GlobalTheory_LeviFactor_Model_uPart_le
-- name    : GlobalTheory.LeviFactor.Model.uPart_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:21:07.854478+00:00
-- url     : https://prove2.me/theorems/bb9c5af8-4fe4-5018-b141-afa9e5509e26
-- title:
--   Model: u Part le
-- statement:
--   The Model construction uses the u Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L18-L23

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

theorem GlobalTheory.LeviFactor.Model.uPart_le (hW : IsIsoFlag ε j W) : uPart ε (W (Fin.last a)) ≤ leviOne ε W := by sorry
