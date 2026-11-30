-- Prove2me | Theorems.hex_7f.hex_99.Thm_Formalism_MainNotions_G_ColumnFamilies_commute_pow_apply_of_commute
-- name    : Formalism.MainNotions.G.ColumnFamilies.commute_pow_apply_of_commute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:33.70432+00:00
-- url     : https://prove2.me/theorems/7f99da08-2bc4-5cbf-82fc-ec829be9cc1f
-- title:
--   Column Families: commute pow apply of commute
-- statement:
--   The Column Families construction uses the commute pow apply of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DividedPowerReverseDividedPowerEqSelf.lean#L37-L41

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

theorem Formalism.MainNotions.G.ColumnFamilies.commute_pow_apply_of_commute {A : Type*} [AddCommGroup A] [Module (KK O) A] (X Y : Module.End (KK O) A)
    (h : ∀ x, X (Y x) = Y (X x)) (k : ℕ) (x : A) : X ((Y ^ k) x) = (Y ^ k) (X x) := by sorry
