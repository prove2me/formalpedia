-- Prove2me | Theorems.hex_72.hex_cb.Thm_Formalism_MainNotions_G_GLWeightTheory_stable_enveloping_monoid_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.stable_enveloping_monoid_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:46.083815+00:00
-- url     : https://prove2.me/theorems/72cbc715-0f64-4baf-855e-ec375769ccd5
-- title:
--   GLWeight Theory: stable enveloping monoid mem
-- statement:
--   The GLWeight Theory construction uses the stable enveloping monoid mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L129-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L129-L139

import Definitions.hex_d1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightLatticeOfFirstPart
import Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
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

theorem Formalism.MainNotions.G.GLWeightTheory.stable_enveloping_monoid_mem {E : GLOps n (KK O) V} {W : Submodule (KK O) V} (hW : ∀ a b, ∀ y ∈ W, E a b y ∈ W)
    {u : Module.End (KK O) V} (hu : u ∈ Umon E) : ∀ x ∈ W, u x ∈ W := by sorry
