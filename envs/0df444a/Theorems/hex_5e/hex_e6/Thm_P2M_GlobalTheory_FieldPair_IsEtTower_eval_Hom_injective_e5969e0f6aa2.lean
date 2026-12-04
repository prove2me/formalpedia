-- Prove2me | Theorems.hex_5e.hex_e6.Thm_P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_injective_e5969e0f6aa2
-- name    : P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_injective_e5969e0f6aa2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:45:26.415194+00:00
-- url     : https://prove2.me/theorems/5ee64e11-1723-51f4-b647-161bee7ffb4b
-- title:
--   P2 M Global Theory Field Pair Is Et Tower eval Hom injective e5969e0f6aa2: P2 M Global Theory Field Pair Is Et Tower eval Hom injective e5969e0f6aa2
-- statement:
--   The P2 M Global Theory Field Pair Is Et Tower eval Hom injective e5969e0f6aa2 construction uses the P2 M Global Theory Field Pair Is Et Tower eval Hom injective e5969e0f6aa2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFreeGenTopFormEtaleTowerTranscendenceBasis.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFreeGenTopFormEtaleTowerTranscendenceBasis.lean#L53-L63

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialIdealEqBotOfPderivStableNoConstantsStatement
import Definitions.hex_06.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicIndependentEtaleTowerCoordinatesStatement
import Definitions.hex_9f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOverMvPolynomialRangeEtaleTowerStatement
import Definitions.hex_61.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicMvPolynomialEvalAdjoinEtaleTowerCoordStatement
import Definitions.hex_af.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfSubringIsAlgebraicStatement
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenTopFormEtaleTowerTranscendenceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair

theorem P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_injective_e5969e0f6aa2 {K L : Type} [Field K] [Field L] {cK : ℂ →+* K}
    {cL : ℂ →+* L} {r : ℕ} {R : Subring K} {T : Subring L} {ι : R →+* T} {ψ : T →+* R}
    {τ : Fin r → T} (h : IsEtTower cK R cL T ι ψ τ) :
    Function.Injective (MvPolynomial.eval₂Hom ι τ) := by sorry

alias «GlobalTheory».«FieldPair».«IsEtTower».«eval₂Hom_injective» := P2M_GlobalTheory_FieldPair_IsEtTower_eval_Hom_injective_e5969e0f6aa2
