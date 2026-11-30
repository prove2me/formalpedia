-- Prove2me | Theorems.hex_74.hex_54.Thm_ReciprocityTheory_EigenFramesTheory_eig_norm_intCast
-- name    : ReciprocityTheory.EigenFramesTheory.eig_norm_intCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:03:07.693982+00:00
-- url     : https://prove2.me/theorems/74549972-4205-421a-a707-e6a6cd877c1b
-- title:
--   Eigen Frames Theory: eig norm int Cast
-- statement:
--   The Eigen Frames Theory construction uses the eig norm int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L42-L44

import Mathlib
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open ReciprocityTheory ReciprocityTheory.EigenFramesTheory

theorem ReciprocityTheory.EigenFramesTheory.eig_norm_intCast {p : ℕ} [Fact p.Prime] {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : ‖(z : ℂ_[p])‖ = 1 := by sorry
