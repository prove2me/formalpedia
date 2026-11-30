-- Prove2me | Theorems.hex_b7.hex_c6.Thm_GlobalTheory_PolyTensor_exists_piTensor_equiv
-- name    : GlobalTheory.PolyTensor.exists_piTensor_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:22:11.655138+00:00
-- url     : https://prove2.me/theorems/b7c6801b-1d7f-4b87-ad1c-445d7dcc9107
-- title:
--   Poly Tensor: exists pi Tensor equiv
-- statement:
--   The Poly Tensor construction uses the exists pi Tensor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPiTensorMvPolynomialProdEquiv.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPiTensorMvPolynomialProdEquiv.lean#L34-L56

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
noncomputable section
open GlobalTheory GlobalTheory.PolyTensor

theorem GlobalTheory.PolyTensor.exists_piTensor_equiv : ∀ (ι σ : Type) [Fintype ι],
    ∃ e : (⨂[ℂ] _ : ι, MvPolynomial σ ℂ) ≃ₗ[ℂ] MvPolynomial (ι × σ) ℂ,
      ∀ f : ι → MvPolynomial σ ℂ,
        e (PiTensorProduct.tprod ℂ f) = ∏ τ, rename (Prod.mk τ) (f τ) := by sorry
