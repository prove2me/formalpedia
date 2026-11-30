-- Prove2me | Theorems.hex_d3.hex_45.Thm_GlobalTheory_SmGL_IndTensor_eq_zero_of_prodForm
-- name    : GlobalTheory.SmGL.IndTensor.eq_zero_of_prodForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:22:23.266174+00:00
-- url     : https://prove2.me/theorems/d34515a7-59a5-42a0-9b30-e50b0e393491
-- title:
--   Ind Tensor: eq zero of prod Form
-- statement:
--   The Ind Tensor construction uses the eq zero of prod Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L26-L35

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
variable {α : Type} [Fintype α] {W V : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem GlobalTheory.SmGL.IndTensor.eq_zero_of_prodForm (t : ⨂[ℂ] i, W i) (h : ∀ l, prodForm l t = 0) : t = 0 := by sorry
