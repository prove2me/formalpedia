-- Prove2me | Theorems.hex_89.hex_72.Thm_Formalism_MainNotions_G_GLWeightTheory_normal_order_length_eq
-- name    : Formalism.MainNotions.G.GLWeightTheory.normal_order_length_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:38:08.014741+00:00
-- url     : https://prove2.me/theorems/8972738b-ea72-5b26-ae10-a3df116952d6
-- title:
--   GLWeight Theory: normal order length eq
-- statement:
--   The GLWeight Theory construction uses the normal order length eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L83-L89

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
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

theorem Formalism.MainNotions.G.GLWeightTheory.normal_order_length_eq {n : ℕ} {ord : List (Fin n × Fin n)} (h : NormalOrder n ord) : ord.length = N0 n := by sorry
