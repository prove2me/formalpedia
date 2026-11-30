-- Prove2me | Theorems.hex_ab.hex_aa.Thm_GlobalTheory_SmGL_StagesTwo_deltaHalf_lex
-- name    : GlobalTheory.SmGL.StagesTwo.deltaHalf_lex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:48.189252+00:00
-- url     : https://prove2.me/theorems/abaa4cc8-01c4-5b4f-a843-3b102acb6941
-- title:
--   Stages Two: delta Half lex
-- statement:
--   The Stages Two construction uses the delta Half lex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L148-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L148-L173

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

theorem GlobalTheory.SmGL.StagesTwo.deltaHalf_lex (g : Levi k m) :
    deltaHalf k m g = absPow k ((Fintype.card (Σ j, m (toLex (Sum.inr j))) : ℂ) / 2)
        (∏ i, GeneralLinearGroup.det (g (toLex (Sum.inl i)))) *
      absPow k (-(Fintype.card (Σ i, m (toLex (Sum.inl i))) : ℂ) / 2)
        (∏ j, GeneralLinearGroup.det (g (toLex (Sum.inr j)))) *
      deltaHalf k (fun i => m (toLex (Sum.inl i))) (fun i => g (toLex (Sum.inl i))) *
      deltaHalf k (fun j => m (toLex (Sum.inr j))) (fun j => g (toLex (Sum.inr j))) := by sorry
