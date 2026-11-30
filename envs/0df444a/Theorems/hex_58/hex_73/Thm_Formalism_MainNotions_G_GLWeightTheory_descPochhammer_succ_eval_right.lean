-- Prove2me | Theorems.hex_58.hex_73.Thm_Formalism_MainNotions_G_GLWeightTheory_descPochhammer_succ_eval_right
-- name    : Formalism.MainNotions.G.GLWeightTheory.descPochhammer_succ_eval_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:36:12.209852+00:00
-- url     : https://prove2.me/theorems/5873ae19-c594-542b-9e63-ef28407d33e5
-- title:
--   GLWeight Theory: desc Pochhammer succ eval right
-- statement:
--   The GLWeight Theory construction uses the desc Pochhammer succ eval right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L11-L14

import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
import Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.descPochhammer_succ_eval_right (j : ℕ) (x : ℤ) :
    (descPochhammer ℤ (j + 1)).eval x = (descPochhammer ℤ j).eval x * (x - j) := by sorry
