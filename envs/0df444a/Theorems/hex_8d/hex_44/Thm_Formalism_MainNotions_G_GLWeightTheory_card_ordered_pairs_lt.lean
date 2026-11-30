-- Prove2me | Theorems.hex_8d.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_card_ordered_pairs_lt
-- name    : Formalism.MainNotions.G.GLWeightTheory.card_ordered_pairs_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:37:00.105129+00:00
-- url     : https://prove2.me/theorems/8d44d5e0-5911-5a65-b195-0ae02be19577
-- title:
--   GLWeight Theory: card ordered pairs lt
-- statement:
--   The GLWeight Theory construction uses the card ordered pairs lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L66-L81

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

theorem Formalism.MainNotions.G.GLWeightTheory.card_ordered_pairs_lt (n : ℕ) : (univ.filter fun ab : Fin n × Fin n => ab.1 < ab.2).card = N0 n := by sorry
