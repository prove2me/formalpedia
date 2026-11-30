-- Prove2me | Theorems.hex_9c.hex_fa.Thm_DimdPolyLEAN_lowAnnulusProjection
-- name    : DimdPolyLEAN.lowAnnulusProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:19:53.614272+00:00
-- url     : https://prove2.me/theorems/9cfaf7d6-7c0a-431d-882c-0bbb172c8303
-- title:
--   Dimd Poly LEAN: low Annulus Projection
-- statement:
--   The Dimd Poly LEAN construction uses the low Annulus Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ProductAnnulusLocalization.lean#L563-L674
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/ProductAnnulusLocalization.lean#L563-L674

module
public import Definitions.hex_b0.hex_06.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Definitions
public import Definitions.hex_7e.hex_65.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_BlockLocalization
public import Definitions.hex_23.hex_25.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ProductBasisAndAnnuli
public import Definitions.hex_9b.hex_7b.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_TensorBasis
public import Mathlib.Tactic.NormNum.Parity
public import Definitions.hex_d6.hex_1b.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ProductAnnulusLocalization
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped BigOperators
noncomputable section
open DimdPolyLEAN

theorem DimdPolyLEAN.lowAnnulusProjection
    {d : Nat} (hd : 0 < d) (kappa : MultiIndex d)
    (J : Nat) :
    ∃ E : Finset (Idx d), ∃ rho : ℝ, 0 < rho ∧
      ∀ {H : Pkappa d kappa},
        ‖H‖ = 1 ->
        Finset.sum E (fun alpha => ‖coeffPkappa H alpha‖ ^ 2) <= rho ->
        lowAnnulusMass J (ofPkappa kappa H) <= 1 / 4 := by sorry
