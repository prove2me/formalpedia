-- Prove2me | Theorems.hex_cd.hex_f1.Thm_Formalism_MainNotions_G_GLWeightTheory_sizes_bound_of_log_estimates
-- name    : Formalism.MainNotions.G.GLWeightTheory.sizes_bound_of_log_estimates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:07.201334+00:00
-- url     : https://prove2.me/theorems/cdf18473-570c-5eb0-8e6c-56a1b8972536
-- title:
--   GLWeight Theory: sizes bound of log estimates
-- statement:
--   The GLWeight Theory construction uses the sizes bound of log estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L207-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L207-L228

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.sizes_bound_of_log_estimates (D : Formalism.BasicNotions.D7) (h : SimpleRaisingKillsExtremalProjector) : adm5 D := by sorry
