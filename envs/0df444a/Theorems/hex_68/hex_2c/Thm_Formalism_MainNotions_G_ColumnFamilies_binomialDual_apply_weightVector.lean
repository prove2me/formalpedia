-- Prove2me | Theorems.hex_68.hex_2c.Thm_Formalism_MainNotions_G_ColumnFamilies_binomialDual_apply_weightVector
-- name    : Formalism.MainNotions.G.ColumnFamilies.binomialDual_apply_weightVector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:28:08.166134+00:00
-- url     : https://prove2.me/theorems/682c1552-7561-5cf7-b896-4073f7ebb55f
-- title:
--   Column Families: binomial Dual apply weight Vector
-- statement:
--   The Column Families construction uses the binomial Dual apply weight Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L62-L74

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ColumnFamilies.binomialDual_apply_weightVector [CharZero K] (E : GLOps n K V) (a : Fin n) (k : ℕ) (φ : Module.Dual K V) {nu : Fin n → ℤ}
    {x : V} (hx : x ∈ weightSp E nu) :
    binomE (dualOps E) a k φ x = ((Ring.choose (-(nu a)) k : ℤ) : K) * φ x := by sorry
