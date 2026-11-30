-- Prove2me | Theorems.hex_84.hex_5c.Thm_Formalism_MainNotions_G_GLWeightTheory_homRep_ell_bounded_by_target
-- name    : Formalism.MainNotions.G.GLWeightTheory.homRep_ell_bounded_by_target
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:07.56113+00:00
-- url     : https://prove2.me/theorems/845c07f4-7b30-5a19-9f15-fea364ab0e52
-- title:
--   GLWeight Theory: hom Rep ell bounded by target
-- statement:
--   The GLWeight Theory construction uses the hom Rep ell bounded by target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L132-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L132-L170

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

theorem Formalism.MainNotions.G.GLWeightTheory.homRep_ell_bounded_by_target : HomRepEllBoundedByTarget := by sorry
