-- Prove2me | Theorems.hex_8e.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_zero_hwv_end_scalar
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_zero_hwv_end_scalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:08.814295+00:00
-- url     : https://prove2.me/theorems/8e115594-49fc-45a9-9585-33e51cef769c
-- title:
--   GLWeight Theory: weight zero hwv end scalar
-- statement:
--   The GLWeight Theory construction uses the weight zero hwv end scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/TraceProjectionIsInvProj.lean#L111-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/TraceProjectionIsInvProj.lean#L111-L148

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.weight_zero_hwv_end_scalar [NeZero n] [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V}
    {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) {f0 : Module.End (KK O) V}
    (hf : IsHWV (adjointEndAction E) 0 f0) : ∃ c : KK O, f0 = c • 1 := by sorry
