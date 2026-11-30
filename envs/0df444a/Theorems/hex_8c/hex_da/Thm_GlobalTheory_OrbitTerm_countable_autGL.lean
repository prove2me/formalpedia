-- Prove2me | Theorems.hex_8c.hex_da.Thm_GlobalTheory_OrbitTerm_countable_autGL
-- name    : GlobalTheory.OrbitTerm.countable_autGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:21.345821+00:00
-- url     : https://prove2.me/theorems/8cdafa7e-f8bc-5f38-bf03-42ab24a30a51
-- title:
--   Orbit Term: countable aut GL
-- statement:
--   The Orbit Term construction uses the countable aut GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L112-L118

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.OrbitTerm.countable_autGL (Λ : Submodule (𝓞 E) (Fin j → E)) : (autGL E j Λ).Countable := by sorry
