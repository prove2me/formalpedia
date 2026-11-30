-- Prove2me | Theorems.hex_54.hex_3a.Thm_Formalism_MainNotions_G_GLWeightTheory_divided_power_kills_kernel
-- name    : Formalism.MainNotions.G.GLWeightTheory.divided_power_kills_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:36:18.390587+00:00
-- url     : https://prove2.me/theorems/543adf40-eb59-5bea-ad72-3cfa59c603d4
-- title:
--   GLWeight Theory: divided power kills kernel
-- statement:
--   The GLWeight Theory construction uses the divided power kills kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L53-L60

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.divided_power_kills_kernel (E : GLOps n K V) (a b : Fin n) (k : ℕ) (hk : k ≠ 0) (x : V) (h : E a b x = 0) :
    divPowE E a b k x = 0 := by sorry
