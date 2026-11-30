-- Prove2me | Theorems.hex_74.hex_3e.Thm_GlobalTheory_exists_fractionalIdeal_eq_span_image
-- name    : GlobalTheory.exists_fractionalIdeal_eq_span_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:19.889915+00:00
-- url     : https://prove2.me/theorems/743e0f03-54fd-41de-b552-d460d7ba73f3
-- title:
--   Global Theory: exists fractional Ideal eq span image
-- statement:
--   The Global Theory construction uses the exists fractional Ideal eq span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L98-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L98-L107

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

theorem GlobalTheory.exists_fractionalIdeal_eq_span_image (τ : E →+* L) {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h𝔞 : 𝔞 ≠ 0) :
    ∃ 𝔠 : FractionalIdeal (𝓞 L)⁰ L, 𝔠 ≠ 0 ∧ (𝔠 : Submodule (𝓞 L) L) = Submodule.span (𝓞 L) (τ '' 𝔞) ∧
      Real.log (FractionalIdeal.absNorm 𝔠) / finrank ℚ L = Real.log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E := by sorry
