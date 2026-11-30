-- Prove2me | Theorems.hex_c7.hex_1b.Thm_Formalism_MainNotions_G_ColumnFamilies_reflectedWeight_succ_eq_add_root
-- name    : Formalism.MainNotions.G.ColumnFamilies.reflectedWeight_succ_eq_add_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:25.330868+00:00
-- url     : https://prove2.me/theorems/c71b8b67-74e5-5a6d-be31-5819c55a5796
-- title:
--   Column Families: reflected Weight succ eq add root
-- statement:
--   The Column Families construction uses the reflected Weight succ eq add root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L66-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L66-L96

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

theorem Formalism.MainNotions.G.ColumnFamilies.reflectedWeight_succ_eq_add_root {mu : Fin n → ℤ} {t : ℕ} (a : Fin n) (ha : a.val = t) (ht : 2 * (t + 1) ≤ n) (k : ℕ)
    (hk : mu a - mu (Fin.rev a) = (k : ℤ)) :
    reflectedWeight mu t + (k : ℤ) • rootW (Fin.rev a) a = reflectedWeight mu (t + 1) := by sorry
