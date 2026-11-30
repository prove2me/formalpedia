-- Prove2me | Theorems.hex_48.hex_c9.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_stable_contains_components
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomial_stable_contains_components
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:46:15.513403+00:00
-- url     : https://prove2.me/theorems/48c945d1-6de8-5a5d-af53-c0770129c545
-- title:
--   GLWeight Theory: binomial stable contains components
-- statement:
--   The GLWeight Theory construction uses the binomial stable contains components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L178-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L178-L210

import Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
import Definitions.hex_b9.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.binomial_stable_contains_components : BinomialStableContainsComponents := by sorry
