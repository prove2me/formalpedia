-- Prove2me | Theorems.hex_84.hex_f4.Thm_GlobalTheory_FrechetOpenMapping_sum_Ico_mem
-- name    : GlobalTheory.FrechetOpenMapping.sum_Ico_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:48:46.475963+00:00
-- url     : https://prove2.me/theorems/84f4e79f-bb62-57fb-a810-4b7dfbed702b
-- title:
--   Frechet Open Mapping: sum Ico mem
-- statement:
--   The Frechet Open Mapping construction uses the sum Ico mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L55-L64

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Pointwise
open GlobalTheory
open GlobalTheory.FrechetOpenMapping
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

theorem GlobalTheory.FrechetOpenMapping.sum_Ico_mem {U : ℕ → Set E} (h0 : ∀ k, (0 : E) ∈ U k)
    (hadd : ∀ k, ∀ a ∈ U (k + 1), ∀ b ∈ U (k + 1), a + b ∈ U k) {x : ℕ → E}
    (hx : ∀ j, x j ∈ U (j + 1)) : ∀ n m, ∑ j ∈ Finset.Ico m (m + n), x j ∈ U m := by sorry
