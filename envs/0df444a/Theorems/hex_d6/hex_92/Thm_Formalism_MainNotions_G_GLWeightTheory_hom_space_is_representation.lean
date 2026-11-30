-- Prove2me | Theorems.hex_d6.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_hom_space_is_representation
-- name    : Formalism.MainNotions.G.GLWeightTheory.hom_space_is_representation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:02.556638+00:00
-- url     : https://prove2.me/theorems/d692cecf-9dd1-4242-962c-57b2bfd5beea
-- title:
--   GLWeight Theory: hom space is representation
-- statement:
--   The GLWeight Theory construction uses the hom space is representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L128-L130

import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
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

theorem Formalism.MainNotions.G.GLWeightTheory.hom_space_is_representation : HomSpaceIsRepresentation := by sorry
