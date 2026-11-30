-- Prove2me | Theorems.hex_b5.hex_b9.Thm_GlobalTheory_absNorm_extendedHom
-- name    : GlobalTheory.absNorm_extendedHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:38.021359+00:00
-- url     : https://prove2.me/theorems/b5b97b1a-f4ea-41ad-83e0-bfccfa703ea7
-- title:
--   Global Theory: abs Norm extended Hom
-- statement:
--   The Global Theory construction uses the abs Norm extended Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L82-L96

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]

theorem GlobalTheory.absNorm_extendedHom [Algebra E L] (𝔞 : FractionalIdeal (𝓞 E)⁰ E) :
    FractionalIdeal.absNorm (FractionalIdeal.extendedHom L (𝓞 L) 𝔞) = FractionalIdeal.absNorm 𝔞 ^ finrank E L := by sorry
