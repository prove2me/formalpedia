-- Prove2me | Theorems.hex_d4.hex_fe.Thm_Formalism_MainNotions_G_ColumnFamilies_dualOperators_iSup_weightSpace_eq_top
-- name    : Formalism.MainNotions.G.ColumnFamilies.dualOperators_iSup_weightSpace_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:59.165221+00:00
-- url     : https://prove2.me/theorems/d4fe1d0c-895b-529b-931f-7dabdcfadbb2
-- title:
--   Column Families: dual Operators i Sup weight Space eq top
-- statement:
--   The Column Families construction uses the dual Operators i Sup weight Space eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/HighestWeightSpaceEqSpanHighestWeightVector.lean#L35-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/HighestWeightSpaceEqSpanHighestWeightVector.lean#L35-L73

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ColumnFamilies.dualOperators_iSup_weightSpace_eq_top [CharZero K] [FiniteDimensional K V] (E : GLOps n K V)
    (hE : (⨆ nu : Fin n → ℤ, weightSp E nu) = ⊤) : (⨆ nu : Fin n → ℤ, weightSp (dualOps E) nu) = ⊤ := by sorry
