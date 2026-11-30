-- Prove2me | Theorems.hex_71.hex_0d.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_injective
-- name    : GlobalTheory.SmGL.IndTensor.tensorMap_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:36.340959+00:00
-- url     : https://prove2.me/theorems/710d8a94-ddfd-59fe-8817-79f17fa0deb7
-- title:
--   Ind Tensor: tensor Map injective
-- statement:
--   The Ind Tensor construction uses the tensor Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L192-L195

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
  [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {P : ∀ i, Subgroup (G i)} (τ : ∀ i, Representation ℂ (P i) (V i))
variable (ρ : Representation ℂ (Subgroup.pi Set.univ P) (⨂[ℂ] i, V i))
  (hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩)

theorem GlobalTheory.SmGL.IndTensor.tensorMap_injective : Function.Injective (tensorMap τ ρ hρ) := by sorry
