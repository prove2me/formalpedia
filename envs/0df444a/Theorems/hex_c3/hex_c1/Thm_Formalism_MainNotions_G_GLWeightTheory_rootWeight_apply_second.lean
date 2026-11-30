-- Prove2me | Theorems.hex_c3.hex_c1.Thm_Formalism_MainNotions_G_GLWeightTheory_rootWeight_apply_second
-- name    : Formalism.MainNotions.G.GLWeightTheory.rootWeight_apply_second
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:20.741548+00:00
-- url     : https://prove2.me/theorems/c3c1a997-e9ac-5fd7-b64e-89dd20dd9870
-- title:
--   GLWeight Theory: root Weight apply second
-- statement:
--   The GLWeight Theory construction uses the root Weight apply second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L14-L15

import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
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

theorem Formalism.MainNotions.G.GLWeightTheory.rootWeight_apply_second {n : ℕ} {a c : Fin n} (h : a ≠ c) : rootW a c c = -1 := by sorry
