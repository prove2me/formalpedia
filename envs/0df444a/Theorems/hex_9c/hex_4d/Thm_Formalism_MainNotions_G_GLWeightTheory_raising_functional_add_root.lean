-- Prove2me | Theorems.hex_9c.hex_4d.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_functional_add_root
-- name    : Formalism.MainNotions.G.GLWeightTheory.raising_functional_add_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:54.352315+00:00
-- url     : https://prove2.me/theorems/9c4d67a6-82c4-5cd4-905a-e58e175bff91
-- title:
--   GLWeight Theory: raising functional add root
-- statement:
--   The GLWeight Theory construction uses the raising functional add root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L14-L19

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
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

theorem Formalism.MainNotions.G.GLWeightTheory.raising_functional_add_root {n : ℕ} (mu : Fin n → ℤ) (a b : Fin n) :
    raisingFunctional (mu + rootW a b) = raisingFunctional mu + ((b.val : ℤ) - (a.val : ℤ)) := by sorry
