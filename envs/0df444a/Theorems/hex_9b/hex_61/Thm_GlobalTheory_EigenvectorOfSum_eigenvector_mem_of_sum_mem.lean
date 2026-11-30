-- Prove2me | Theorems.hex_9b.hex_61.Thm_GlobalTheory_EigenvectorOfSum_eigenvector_mem_of_sum_mem
-- name    : GlobalTheory.EigenvectorOfSum.eigenvector_mem_of_sum_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:13.893937+00:00
-- url     : https://prove2.me/theorems/9b615145-b4bb-4b56-98b1-466bb5b77b1d
-- title:
--   Eigenvector Of Sum: eigenvector mem of sum mem
-- statement:
--   The Eigenvector Of Sum construction uses the eigenvector mem of sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EigenvectorMemOfSumMem.lean#L5-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EigenvectorMemOfSumMem.lean#L5-L44

import Mathlib
import Definitions.hex_0f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenvectorMemOfSumMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EigenvectorOfSum

theorem GlobalTheory.EigenvectorOfSum.eigenvector_mem_of_sum_mem {L Y I α : Type} [Field L] [AddCommGroup Y] [Module L Y]
    (T : I → Y →ₗ[L] Y) (χ : α → I → L) (hχ : Function.Injective χ) (U : Submodule L Y)
    (hU : ∀ (g : I), ∀ y ∈ U, (T g : Y → Y) y ∈ U) (S : Finset α) (y : α → Y)
    (hy : ∀ a ∈ S, ∀ (g : I), (T g : Y → Y) (y a) = χ a g • y a)
    (hs : ∑ a ∈ S, y a ∈ U) : ∀ a ∈ S, y a ∈ U := by sorry
