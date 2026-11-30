-- Prove2me | Theorems.hex_a2.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_highest_weight_line
-- name    : Formalism.MainNotions.G.GLWeightTheory.irreducible_highest_weight_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:31:00.581717+00:00
-- url     : https://prove2.me/theorems/a23dfb34-969e-5f84-bfc8-880b5e771566
-- title:
--   GLWeight Theory: irreducible highest weight line
-- statement:
--   The GLWeight Theory construction uses the irreducible highest weight line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L83-L94

import Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
import Definitions.hex_a8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestCoordinateFunctional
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

theorem Formalism.MainNotions.G.GLWeightTheory.irreducible_highest_weight_line [NeZero n] [CharZero (KK O)] {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V}
    (hI : IsIrrHW E lam v) {x : V} (hx : x ∈ weightSp E lam) : ∃ c : KK O, x = c • v := by sorry
