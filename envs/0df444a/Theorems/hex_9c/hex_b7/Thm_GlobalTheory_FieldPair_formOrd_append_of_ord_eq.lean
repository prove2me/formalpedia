-- Prove2me | Theorems.hex_9c.hex_b7.Thm_GlobalTheory_FieldPair_formOrd_append_of_ord_eq
-- name    : GlobalTheory.FieldPair.formOrd_append_of_ord_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:29:42.164943+00:00
-- url     : https://prove2.me/theorems/9cb7d639-9355-5a27-bfda-c4414f7a2532
-- title:
--   Field Pair: form Ord append of ord eq
-- statement:
--   The Field Pair construction uses the form Ord append of ord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormOrderWedgeEqOfEtaleTowerHeightOnePrime.lean#L20-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormOrderWedgeEqOfEtaleTowerHeightOnePrime.lean#L20-L115

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtalePolynomialPlaceToPlaceStatement
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenWedgeFormOfFormallyEtaleMvPolynomialStatement
import Definitions.hex_ff.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerWedgeFormMapEqSmulOfBasisStatement
import Definitions.hex_06.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrderWedgeEqOfEtaleTowerHeightOnePrime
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

theorem GlobalTheory.FieldPair.formOrd_append_of_ord_eq : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (n r : ℕ) (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T) (x : Fin n → R) (P : Place cL) (P0 : Place cK),
  IsEtTower cK R cL T ι ψ τ → TrBasis cK (fun i => (x i : K)) → P.IsPrimeOf T → P0.IsPrimeOf R →
  (∀ g : R, g ≠ 0 → P.ord (ι g : L) = P0.ord (g : K)) →
  P.formOrd (dForm cL (Fin.append (fun i => (τ i : L)) (fun i => (ι (x i) : L)))) = P0.formOrd (dForm cK (fun i => (x i : K))) := by sorry
