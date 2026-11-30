-- Prove2me | Theorems.hex_b2.hex_9a.Thm_Formalism_MainNotions_G_ColumnFamilies_exists_integral_reflected_weight_vector
-- name    : Formalism.MainNotions.G.ColumnFamilies.exists_integral_reflected_weight_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:58.819261+00:00
-- url     : https://prove2.me/theorems/b29aa896-d26a-5289-9b55-ee887d14efab
-- title:
--   Column Families: exists integral reflected weight vector
-- statement:
--   The Column Families construction uses the exists integral reflected weight vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L98-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L98-L144

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.ColumnFamilies.exists_integral_reflected_weight_vector [CharZero (KK O)] {E : GLOps n (KK O) V} {mu : Fin n → ℤ} {v : V} (hI : IsIrrHW E mu v) (t : ℕ)
    (ht : 2 * t ≤ n) :
    ∃ y ∈ Delta (O := O) E v, y ∈ weightSp E (reflectedWeight mu t) ∧
      (∀ a : Fin n, t ≤ a.val → a < Fin.rev a → E a (Fin.rev a) y = 0) ∧ ∃ u ∈ UZmon E, u y = v := by sorry
