-- Prove2me | Theorems.hex_d1.hex_f5.Thm_Formalism_MainNotions_G_ExtremalProjector_restYB_of
-- name    : Formalism.MainNotions.G.ExtremalProjector.restYB_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:10.342867+00:00
-- url     : https://prove2.me/theorems/d1f5408a-0285-5c65-b301-75e0b4bce06d
-- title:
--   Extremal Projector: rest YB of
-- statement:
--   The Extremal Projector construction uses the rest YB of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/YbatStep.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/YbatStep.lean#L93-L102

import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_2e.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatStep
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ExtremalProjector.restYB_of (base : YBat 0 0) (symm : ∀ sg ta, YBat sg ta → YBat ta sg) : RestYB := by sorry
