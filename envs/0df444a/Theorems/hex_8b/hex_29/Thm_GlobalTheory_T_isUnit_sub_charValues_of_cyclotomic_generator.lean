-- Prove2me | Theorems.hex_8b.hex_29.Thm_GlobalTheory_T_isUnit_sub_charValues_of_cyclotomic_generator
-- name    : GlobalTheory.T.isUnit_sub_charValues_of_cyclotomic_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:29:24.833662+00:00
-- url     : https://prove2.me/theorems/8b29decd-8193-537c-b4f9-7902ff2f6fa8
-- title:
--   T: is Unit sub char Values of cyclotomic generator
-- statement:
--   The T construction uses the is Unit sub char Values of cyclotomic generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitSubCharValuesOfCyclotomicGeneratorStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitSubCharValuesOfCyclotomicGeneratorStatement.lean#L14-L15

import Mathlib
import Definitions.hex_d4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitSubCharValuesOfCyclotomicGenerator
import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Definitions.hex_66.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitSubCharValuesOfCyclotomicGeneratorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.ConsExists GlobalTheory.SpanRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_sub_charValues_of_cyclotomic_generator : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc) (g0 : G H.E N.Om), orderOf (PadicInt.toZMod ((cycZ (F := H.E) (Ω := N.Om) (N.l i) g0 : ℤ_[N.l i]ˣ) : ℤ_[N.l i])) = N.l i - 1 → R.t + 1 < N.l i → ∀ a ∈ Finset.Icc 1 R.t, ∀ b ∈ Finset.Icc 1 R.t, a ≠ b → IsUnit (((N.chi i a g0 : (N.O i)ˣ) : N.O i) - ((N.chi i b g0 : (N.O i)ˣ) : N.O i)) := by sorry
