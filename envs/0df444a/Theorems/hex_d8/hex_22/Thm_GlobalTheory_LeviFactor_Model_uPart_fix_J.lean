-- Prove2me | Theorems.hex_d8.hex_22.Thm_GlobalTheory_LeviFactor_Model_uPart_fix_J
-- name    : GlobalTheory.LeviFactor.Model.uPart_fix_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:32.259875+00:00
-- url     : https://prove2.me/theorems/d8227e73-398a-5f82-affc-1467502a6002
-- title:
--   Model: u Part fix J
-- statement:
--   The Model construction uses the u Part fix J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L12-L16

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

theorem GlobalTheory.LeviFactor.Model.uPart_fix_J {L : Submodule ℂ (Fin n → ℂ)} {g : UJ ε} (hg : g ∈ uPart ε L) {y : Fin n → ℂ} (hy : y ∈ L) :
    uMat g *ᵥ (Jm ε *ᵥ y) = Jm ε *ᵥ y := by sorry
