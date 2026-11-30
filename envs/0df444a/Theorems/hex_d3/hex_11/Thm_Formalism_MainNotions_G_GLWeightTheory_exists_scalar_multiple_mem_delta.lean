-- Prove2me | Theorems.hex_d3.hex_11.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_scalar_multiple_mem_delta
-- name    : Formalism.MainNotions.G.GLWeightTheory.exists_scalar_multiple_mem_delta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:35:29.403501+00:00
-- url     : https://prove2.me/theorems/d3111763-b7a1-5b4d-8205-a6ab210dfb88
-- title:
--   GLWeight Theory: exists scalar multiple mem delta
-- statement:
--   The GLWeight Theory construction uses the exists scalar multiple mem delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsScalarMultipleMemDelta.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsScalarMultipleMemDelta.lean#L74-L76

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_ef.hex_08.Def_Lemmata_ClearingDenominators_UmonLeUzmon
import Definitions.hex_13.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsScalarMultipleMemDelta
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

theorem Formalism.MainNotions.G.GLWeightTheory.exists_scalar_multiple_mem_delta {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) (y : V) :
    ∃ o : O, o ≠ 0 ∧ o • y ∈ Delta (O := O) E v := by sorry
