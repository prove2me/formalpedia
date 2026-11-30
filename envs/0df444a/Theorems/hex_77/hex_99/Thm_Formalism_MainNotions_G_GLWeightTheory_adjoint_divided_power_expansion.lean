-- Prove2me | Theorems.hex_77.hex_99.Thm_Formalism_MainNotions_G_GLWeightTheory_adjoint_divided_power_expansion
-- name    : Formalism.MainNotions.G.GLWeightTheory.adjoint_divided_power_expansion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:35:10.285191+00:00
-- url     : https://prove2.me/theorems/7799d2f5-2d6d-5c9c-87b2-9abadd9c67aa
-- title:
--   GLWeight Theory: adjoint divided power expansion
-- statement:
--   The GLWeight Theory construction uses the adjoint divided power expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DeltaIntegralEnvelopingStable.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DeltaIntegralEnvelopingStable.lean#L37-L58

import Definitions.hex_d7.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsIntegralWeightProjections
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.adjoint_divided_power_expansion [CharZero (KK O)] (E : GLOps n (KK O) V) (a b : Fin n) (k : ℕ) (f : Module.End (KK O) V) :
    divPowE (adjointEndAction E) a b k f =
      ∑ m ∈ range (k + 1), ((-1 : KK O) ^ (k - m)) • (divPowE E a b m * f * divPowE E a b (k - m)) := by sorry
