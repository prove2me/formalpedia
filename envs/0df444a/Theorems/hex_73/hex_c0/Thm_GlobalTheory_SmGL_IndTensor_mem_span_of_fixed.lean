-- Prove2me | Theorems.hex_73.hex_c0.Thm_GlobalTheory_SmGL_IndTensor_mem_span_of_fixed
-- name    : GlobalTheory.SmGL.IndTensor.mem_span_of_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:53:35.80964+00:00
-- url     : https://prove2.me/theorems/73c03373-3c5c-5f52-887e-e7bcbfda8957
-- title:
--   Ind Tensor: mem span of fixed
-- statement:
--   The Ind Tensor construction uses the mem span of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L87-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L87-L137

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {G V : α → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem GlobalTheory.SmGL.IndTensor.mem_span_of_fixed {τ : ∀ i, Representation ℂ (G i) (V i)} (hτ : ∀ i, IsSmooth (τ i))
    {H : ∀ i, Subgroup (G i)} (hH : ∀ i, IsCompact (H i : Set (G i))) (w : ⨂[ℂ] i, V i)
    (hw : ∀ h ∈ Subgroup.pi Set.univ H, piTensor τ h w = w) :
    w ∈ Submodule.span ℂ {y | ∃ v : ∀ i, V i, (∀ i, v i ∈ fixed (τ i) (H i)) ∧
      y = PiTensorProduct.tprod ℂ v} := by sorry
