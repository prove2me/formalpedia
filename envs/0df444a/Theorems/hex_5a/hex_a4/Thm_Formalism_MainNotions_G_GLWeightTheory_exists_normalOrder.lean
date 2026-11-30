-- Prove2me | Theorems.hex_5a.hex_a4.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_normalOrder
-- name    : Formalism.MainNotions.G.GLWeightTheory.exists_normalOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:35:24.076979+00:00
-- url     : https://prove2.me/theorems/5aa4e716-b307-587f-b812-acabb51da8b3
-- title:
--   GLWeight Theory: exists normal Order
-- statement:
--   The GLWeight Theory construction uses the exists normal Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L118-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L118-L150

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

theorem Formalism.MainNotions.G.GLWeightTheory.exists_normalOrder (n : ℕ) : ∃ ord, NormalOrder n ord := by sorry
