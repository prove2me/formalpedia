-- Prove2me | Theorems.hex_5f.hex_a2.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_exists
-- name    : Formalism.MainNotions.G.GLWeightTheory.invariant_projection_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:19.132161+00:00
-- url     : https://prove2.me/theorems/5fa2955b-b692-532f-92cf-55f376bf6c60
-- title:
--   GLWeight Theory: invariant projection exists
-- statement:
--   The GLWeight Theory construction uses the invariant projection exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L264-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L264-L316

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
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

theorem Formalism.MainNotions.G.GLWeightTheory.invariant_projection_exists (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : InvariantProjectionExists := by sorry
