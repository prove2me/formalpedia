-- Prove2me | Theorems.hex_74.hex_bd.Thm_P2M_GlobalTheory_SmGL_MultiIrr_ind__parInd_equiv_placed_08949cc401fb
-- name    : P2M_GlobalTheory_SmGL_MultiIrr_ind__parInd_equiv_placed_08949cc401fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:15:02.526447+00:00
-- url     : https://prove2.me/theorems/74bdd6f1-cfb7-5563-9804-31b3b7c9cd22
-- title:
--   P2 M Global Theory Sm GL Multi Irr ind  par Ind equiv placed 08949cc401fb: P2 M Global Theory Sm GL Multi Irr ind  par Ind equiv placed 08949cc401fb
-- statement:
--   The P2 M Global Theory Sm GL Multi Irr ind  par Ind equiv placed 08949cc401fb construction uses the P2 M Global Theory Sm GL Multi Irr ind  par Ind equiv placed 08949cc401fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L21-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L21-L85

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {m : Fin (s + 1) → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {b n : Type} [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem P2M_GlobalTheory_SmGL_MultiIrr_ind__parInd_equiv_placed_08949cc401fb (e : (Σ i, m i) ≃ n) (e' : m 0 ⊕ b ≃ n) (ψ : (Σ i : Fin s, m i.succ) ≃ b)
    (h0 : ∀ x, e' (.inl x) = e ⟨0, x⟩) (h1 : ∀ i x, e' (.inr (ψ ⟨i, x⟩)) = e ⟨i.succ, x⟩)
    (σ₀ : Representation ℂ (GL (m 0) k) V)
    (ρ : Representation ℂ (Levi k fun i : Fin s => m i.succ) W) (σ : Representation ℂ (Levi k m) U)
    (κ : V ⊗[ℂ] W ≃ₗ[ℂ] U)
    (h : ∀ g x, σ g (κ x) = κ (TensorProduct.map (σ₀ (g 0)) (ρ fun i => g i.succ) x)) :
    Nonempty ((ind₂ e' (extTensor σ₀ (parInd ψ ρ))).Equiv (parInd e σ)) := by sorry

alias «GlobalTheory».«SmGL».«MultiIrr».«ind₂_parInd_equiv_placed» := P2M_GlobalTheory_SmGL_MultiIrr_ind__parInd_equiv_placed_08949cc401fb
