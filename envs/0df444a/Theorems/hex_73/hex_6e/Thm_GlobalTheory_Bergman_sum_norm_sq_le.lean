-- Prove2me | Theorems.hex_73.hex_6e.Thm_GlobalTheory_Bergman_sum_norm_sq_le
-- name    : GlobalTheory.Bergman.sum_norm_sq_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:43:18.116729+00:00
-- url     : https://prove2.me/theorems/736eebae-2444-4ca3-ac61-90d314654f4a
-- title:
--   Bergman: sum norm sq le
-- statement:
--   The Bergman construction uses the sum norm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L67-L83

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem GlobalTheory.Bergman.sum_norm_sq_le [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ V) (l : V →ₗ[ℂ] E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ f, ‖l f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    ∑ i, ‖l (b i)‖ ^ 2 ≤ finrank ℂ E * C := by sorry
