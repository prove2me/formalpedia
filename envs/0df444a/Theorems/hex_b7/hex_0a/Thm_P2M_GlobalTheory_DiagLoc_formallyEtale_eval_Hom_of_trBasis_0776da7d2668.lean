-- Prove2me | Theorems.hex_b7.hex_0a.Thm_P2M_GlobalTheory_DiagLoc_formallyEtale_eval_Hom_of_trBasis_0776da7d2668
-- name    : P2M_GlobalTheory_DiagLoc_formallyEtale_eval_Hom_of_trBasis_0776da7d2668
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:31:11.78771+00:00
-- url     : https://prove2.me/theorems/b70a62b5-3751-599f-b234-a65c95e3740b
-- title:
--   P2 M Global Theory Diag Loc formally Etale eval Hom of tr Basis 0776da7d2668: P2 M Global Theory Diag Loc formally Etale eval Hom of tr Basis 0776da7d2668
-- statement:
--   The P2 M Global Theory Diag Loc formally Etale eval Hom of tr Basis 0776da7d2668 construction uses the P2 M Global Theory Diag Loc formally Etale eval Hom of tr Basis 0776da7d2668 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormsGraphLocalRingFreelyGenerated.lean#L20-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopFormsGraphLocalRingFreelyGenerated.lean#L20-L55

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_58.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenWedgeFormOfFormallyEtaleMvPolynomial
import Definitions.hex_f8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleBaseChangeEvalHom
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormsGraphLocalRingFreelyGenerated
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
open GlobalTheory GlobalTheory.DiagLoc

theorem P2M_GlobalTheory_DiagLoc_formallyEtale_eval_Hom_of_trBasis_0776da7d2668 {F : Type} [Field F] (c : ℂ →+* F) {r : ℕ}
    {τ : Fin r → F} (hτ : TrBasis c τ) : (MvPolynomial.eval₂Hom c τ).FormallyEtale := by sorry

alias «GlobalTheory».«DiagLoc».«formallyEtale_eval₂Hom_of_trBasis» := P2M_GlobalTheory_DiagLoc_formallyEtale_eval_Hom_of_trBasis_0776da7d2668
