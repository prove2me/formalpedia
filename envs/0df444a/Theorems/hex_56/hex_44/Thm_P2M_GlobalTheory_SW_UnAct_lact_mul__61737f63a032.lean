-- Prove2me | Theorems.hex_56.hex_44.Thm_P2M_GlobalTheory_SW_UnAct_lact_mul__61737f63a032
-- name    : P2M_GlobalTheory_SW_UnAct_lact_mul__61737f63a032
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:19:59.714883+00:00
-- url     : https://prove2.me/theorems/5644c7ff-992c-5fff-b5bb-47d867762a25
-- title:
--   P2 M Global Theory SW Un Act lact mul  61737f63a032: P2 M Global Theory SW Un Act lact mul  61737f63a032
-- statement:
--   The P2 M Global Theory SW Un Act lact mul  61737f63a032 construction uses the P2 M Global Theory SW Un Act lact mul  61737f63a032 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionPreservesThetaAndInnerProduct.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionPreservesThetaAndInnerProduct.lean#L47-L55

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LactMulFrame
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.UnAct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
omit [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_SW_UnAct_lact_mul__61737f63a032 {Ψ : Finset (E →+* ℂ)} (γ' γ : GL (Fin r) E) (x : Frame Ψ r) :
    lact (γ' * γ) x = lact γ' (lact γ x) := by sorry

alias «GlobalTheory».«SW».«UnAct».«lact_mul'» := P2M_GlobalTheory_SW_UnAct_lact_mul__61737f63a032
