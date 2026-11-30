-- Prove2me | Theorems.hex_74.hex_1c.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_mem_nabla
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_vector_mem_nabla
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:10.444534+00:00
-- url     : https://prove2.me/theorems/741c3254-6d3c-52c9-bd1b-f6501af5b2ba
-- title:
--   GLWeight Theory: highest vector mem nabla
-- statement:
--   The GLWeight Theory construction uses the highest vector mem nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanHighestComponentIntegral.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanHighestComponentIntegral.lean#L89-L93

import Definitions.hex_29.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanLowerDividedPowerMem
import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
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

theorem Formalism.MainNotions.G.GLWeightTheory.highest_vector_mem_nabla [CharZero (KK O)] {E : GLOps n (KK O) V} (hE : IsGLRep E) {lam : Fin n → ℤ} {v : V}
    (hv : IsHWV E lam v) : v ∈ Nabla (O := O) E lam v := by sorry
