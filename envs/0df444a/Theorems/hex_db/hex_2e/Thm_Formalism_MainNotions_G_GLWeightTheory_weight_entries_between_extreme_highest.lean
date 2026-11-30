-- Prove2me | Theorems.hex_db.hex_2e.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_entries_between_extreme_highest
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_entries_between_extreme_highest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:32:57.753894+00:00
-- url     : https://prove2.me/theorems/db2e43d1-5b7c-59ea-bcd2-e604594ae8a9
-- title:
--   GLWeight Theory: weight entries between extreme highest
-- statement:
--   The GLWeight Theory construction uses the weight entries between extreme highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L59-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L59-L80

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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.weight_entries_between_extreme_highest [NeZero n] [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V}
    {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu)
    (h0 : x ≠ 0) (a : Fin n) : lam (lastIdx n) ≤ nu a ∧ nu a ≤ lam 0 := by sorry
