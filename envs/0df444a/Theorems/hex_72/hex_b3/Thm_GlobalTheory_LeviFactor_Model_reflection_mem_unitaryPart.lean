-- Prove2me | Theorems.hex_72.hex_b3.Thm_GlobalTheory_LeviFactor_Model_reflection_mem_unitaryPart
-- name    : GlobalTheory.LeviFactor.Model.reflection_mem_unitaryPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:55.905634+00:00
-- url     : https://prove2.me/theorems/72b3422e-50bc-5a63-bba3-365a13a1ab93
-- title:
--   Model: reflection mem unitary Part
-- statement:
--   The Model construction uses the reflection mem unitary Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L152-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L152-L164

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

theorem GlobalTheory.LeviFactor.Model.reflection_mem_unitaryPart : refl3 ∈ uPart e3 (Submodule.span ℂ {![1, 1, 0]}) ∧ refl3 ≠ 1 ∧
    neg e3 ∉ uPart e3 (Submodule.span ℂ {![1, 1, 0]}) := by sorry
