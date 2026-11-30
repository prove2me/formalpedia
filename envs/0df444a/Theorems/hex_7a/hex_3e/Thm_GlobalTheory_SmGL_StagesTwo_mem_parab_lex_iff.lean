-- Prove2me | Theorems.hex_7a.hex_3e.Thm_GlobalTheory_SmGL_StagesTwo_mem_parab_lex_iff
-- name    : GlobalTheory.SmGL.StagesTwo.mem_parab_lex_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:49.272051+00:00
-- url     : https://prove2.me/theorems/7a3edde7-3102-5241-a050-d99b1d28de4b
-- title:
--   Stages Two: mem parab lex iff
-- statement:
--   The Stages Two construction uses the mem parab lex iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L186-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L186-L207

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable (E : (Σ c, m c) ≃ n) (h : a ⊕ b ≃ n) (ψ₀ : (Σ i, m (toLex (Sum.inl i))) ≃ a)
  (ψ₁ : (Σ j, m (toLex (Sum.inr j))) ≃ b)

theorem GlobalTheory.SmGL.StagesTwo.mem_parab_lex_iff (h0 : ∀ i x, h (.inl (ψ₀ ⟨i, x⟩)) = E ⟨toLex (.inl i), x⟩)
    (h1 : ∀ j x, h (.inr (ψ₁ ⟨j, x⟩)) = E ⟨toLex (.inr j), x⟩) (q : parab k (two h)) :
    (q : GL n k) ∈ parab k E ↔ (blocks k h q).1 ∈ parab k ψ₀ ∧ (blocks k h q).2 ∈ parab k ψ₁ := by sorry
