-- Prove2me | Theorems.hex_8b.hex_0e.Thm_Formalism_MainNotions_G_GLWeightTheory_descPochhammer_succ_eval_add_one
-- name    : Formalism.MainNotions.G.GLWeightTheory.descPochhammer_succ_eval_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:35.807621+00:00
-- url     : https://prove2.me/theorems/8b0eb95f-3299-5655-9c4e-351f8c4d4ff2
-- title:
--   GLWeight Theory: desc Pochhammer succ eval add one
-- statement:
--   The GLWeight Theory construction uses the desc Pochhammer succ eval add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L16-L19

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

theorem Formalism.MainNotions.G.GLWeightTheory.descPochhammer_succ_eval_add_one (j : ℕ) (x : ℤ) :
    (descPochhammer ℤ (j + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℤ j).eval x := by sorry
