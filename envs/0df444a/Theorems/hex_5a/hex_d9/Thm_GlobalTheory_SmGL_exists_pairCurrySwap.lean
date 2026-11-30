-- Prove2me | Theorems.hex_5a.hex_d9.Thm_GlobalTheory_SmGL_exists_pairCurrySwap
-- name    : GlobalTheory.SmGL.exists_pairCurrySwap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:37.192615+00:00
-- url     : https://prove2.me/theorems/5ad93e4a-ccf2-538d-adb9-d926026c734a
-- title:
--   Sm GL: exists pair Curry Swap
-- statement:
--   The Sm GL construction uses the exists pair Curry Swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorDoublyIndexedSwapBlocksEquiv.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorDoublyIndexedSwapBlocksEquiv.lean#L40-L46

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorDoublyIndexedSwapBlocksEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open PiTensorProduct GlobalTheory.PRep GlobalTheory.JacStages
open GlobalTheory GlobalTheory.SmGL
variable {α β : Type} [Finite α] [Finite β]
  (Y : α → β → Type) [∀ i j, AddCommGroup (Y i j)] [∀ i j, Module ℂ (Y i j)]

theorem GlobalTheory.SmGL.exists_pairCurrySwap : ∃ e : (⨂[ℂ] p : (Σ _ : α, β), Y p.1 p.2) ≃ₗ[ℂ] ⨂[ℂ] j, ⨂[ℂ] i, Y i j,
    ∀ x : ∀ p : (Σ _ : α, β), Y p.1 p.2, e (tprod ℂ x) = tprod ℂ fun j => tprod ℂ fun i => x ⟨i, j⟩ := by sorry
