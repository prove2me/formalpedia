-- Prove2me | Theorems.hex_90.hex_da.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_sum_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_sum_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:08.734325+00:00
-- url     : https://prove2.me/theorems/90da1c8b-412d-5a93-8e5e-511a111270de
-- title:
--   GLWeight Theory: isotypic sum stable
-- statement:
--   The GLWeight Theory construction uses the isotypic sum stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L62-L77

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

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_sum_stable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
    (a b : Fin n) {x : V} (hx : x ∈ ⨆ mu : Fin n → ℤ, isoSub E mu) : E a b x ∈ ⨆ mu : Fin n → ℤ, isoSub E mu := by sorry
