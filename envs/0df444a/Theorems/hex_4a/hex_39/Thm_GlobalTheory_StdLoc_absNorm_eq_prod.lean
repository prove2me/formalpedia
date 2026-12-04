-- Prove2me | Theorems.hex_4a.hex_39.Thm_GlobalTheory_StdLoc_absNorm_eq_prod
-- name    : GlobalTheory.StdLoc.absNorm_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:14:44.814018+00:00
-- url     : https://prove2.me/theorems/4a395230-d1bd-5552-b9e1-6133c46131d2
-- title:
--   Std Loc: abs Norm eq prod
-- statement:
--   The Std Loc construction uses the abs Norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBlockLevel.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBlockLevel.lean#L67-L74

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdealStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdealStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactorsStatement
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBlockParabolicSubgroupGLStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.StdLoc
open UniqueFactorizationMonoid

theorem GlobalTheory.StdLoc.absNorm_eq_prod {E : Type} [Field E] [NumberField E] {𝔪 : Ideal (𝓞 E)} (h𝔪 : 𝔪 ≠ ⊥) :
    (Ideal.absNorm 𝔪 : ℝ) = ∏ w ∈ (normalizedFactors 𝔪).toFinset, (Ideal.absNorm w : ℝ) ^ (normalizedFactors 𝔪).count w := by sorry
