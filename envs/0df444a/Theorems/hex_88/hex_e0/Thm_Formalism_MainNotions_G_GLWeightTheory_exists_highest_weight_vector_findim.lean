-- Prove2me | Theorems.hex_88.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_highest_weight_vector_findim
-- name    : Formalism.MainNotions.G.GLWeightTheory.exists_highest_weight_vector_findim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:39:37.312697+00:00
-- url     : https://prove2.me/theorems/88e02ba0-b55b-4ea2-aec9-14b1a6b6e5cc
-- title:
--   GLWeight Theory: exists highest weight vector findim
-- statement:
--   The GLWeight Theory construction uses the exists highest weight vector findim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L21-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L21-L60

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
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

theorem Formalism.MainNotions.G.GLWeightTheory.exists_highest_weight_vector_findim {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] {E : GLOps n K V} (hE : IsGLRep E) :
    ∃ mu v, IsHWV E mu v := by sorry
