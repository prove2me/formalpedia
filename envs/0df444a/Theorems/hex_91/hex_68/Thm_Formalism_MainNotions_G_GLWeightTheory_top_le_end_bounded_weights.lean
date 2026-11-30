-- Prove2me | Theorems.hex_91.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_top_le_end_bounded_weights
-- name    : Formalism.MainNotions.G.GLWeightTheory.top_le_end_bounded_weights
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:07.135818+00:00
-- url     : https://prove2.me/theorems/9168ab6b-9fd4-4f31-a522-e6f42d008999
-- title:
--   GLWeight Theory: top le end bounded weights
-- statement:
--   The GLWeight Theory construction uses the top le end bounded weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L69-L74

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

theorem Formalism.MainNotions.G.GLWeightTheory.top_le_end_bounded_weights [NeZero n] {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) :
    (⊤ : Submodule (KK O) V) ≤ ⨆ nu, ⨆ (_ : nu 0 ≤ lam 0 ∧ lam (lastIdx n) ≤ nu (lastIdx n)), weightSp E nu := by sorry
