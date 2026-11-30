-- Prove2me | Theorems.hex_7b.hex_56.Thm_Formalism_MainNotions_G_GLWeightTheory_raise_lower_dividedPower_binomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.raise_lower_dividedPower_binomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:02.983141+00:00
-- url     : https://prove2.me/theorems/7b564567-f137-5784-9ff2-cc17667d50fc
-- title:
--   GLWeight Theory: raise lower divided Power binomial
-- statement:
--   The GLWeight Theory construction uses the raise lower divided Power binomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L128-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L128-L161

import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
import Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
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

theorem Formalism.MainNotions.G.GLWeightTheory.raise_lower_dividedPower_binomial [CharZero (KK O)] {E : GLOps n (KK O) V} (hE : IsGLRep E) {a b : Fin n} (hab : a ≠ b)
    {nu : Fin n → ℤ} {y : V} (hy : y ∈ weightSp E nu) (k l : ℕ) :
    divPowE E a b k (divPowE E b a l y) = ∑ j ∈ range (k + 1),
      if j ≤ l then ((Ring.choose (nu a - nu b + k - l) j : ℤ) : KK O) •
        divPowE E b a (l - j) (divPowE E a b (k - j) y) else 0 := by sorry
