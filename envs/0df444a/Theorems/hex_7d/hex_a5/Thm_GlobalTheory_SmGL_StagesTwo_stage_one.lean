-- Prove2me | Theorems.hex_7d.hex_a5.Thm_GlobalTheory_SmGL_StagesTwo_stage_one
-- name    : GlobalTheory.SmGL.StagesTwo.stage_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:23:35.4639+00:00
-- url     : https://prove2.me/theorems/7da5fc81-cda0-5399-b6b8-5595b3cada99
-- title:
--   Stages Two: stage one
-- statement:
--   The Stages Two construction uses the stage one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L72-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L72-L96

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
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {β : Type} [Fintype β] [LinearOrder β] {m : β → Type} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem GlobalTheory.SmGL.StagesTwo.stage_one (h : a ⊕ b ≃ n) (ψ : (Σ j, m j) ≃ b) (σ₀ : Representation ℂ (GL a k) V)
    (ρ : Representation ℂ (Levi k m) W) (σ : Representation ℂ (mid k h ψ) U) (κ : V ⊗[ℂ] W ≃ₗ[ℂ] U)
    (hσ : ∀ (q : parab k (two h)) (hq : (q : GL n k) ∈ mid k h ψ) (hb : (blocks k h q).2 ∈ parab k ψ) x,
      σ ⟨q, hq⟩ (κ x) = ((deltaHalf k (Two a b) (leviProj k (two h) q) *
        deltaHalf k m (leviProj k ψ ⟨_, hb⟩) : ℂˣ) : ℂ) •
        κ (TensorProduct.map (σ₀ (blocks k h q).1) (ρ (leviProj k ψ ⟨_, hb⟩)) x)) :
    Nonempty ((ind₂ h (extTensor σ₀ (parInd ψ ρ))).Equiv (smInd (mid k h ψ) σ)) := by sorry
