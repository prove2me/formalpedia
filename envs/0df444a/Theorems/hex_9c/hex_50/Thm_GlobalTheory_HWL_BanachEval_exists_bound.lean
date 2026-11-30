-- Prove2me | Theorems.hex_9c.hex_50.Thm_GlobalTheory_HWL_BanachEval_exists_bound
-- name    : GlobalTheory.HWL.BanachEval.exists_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:44:42.702635+00:00
-- url     : https://prove2.me/theorems/9c504b24-6548-5dfe-8a75-67ef233d9f6a
-- title:
--   Banach Eval: exists bound
-- statement:
--   The Banach Eval construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableNorm.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableNorm.lean#L24-L32

import Mathlib
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_93.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableNorm
import Theorems.hex_0c.hex_79.Thm_GlobalTheory_HWL_Disc_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachEval
open PowerSeries Filter Finset GlobalTheory.HWL.Disc
variable {K : Type} [NormedField K] {N : Type} [NormedCommRing N]
variable {c : K →+* N} {ν : N}

theorem GlobalTheory.HWL.BanachEval.exists_bound (hc : Bdd c) (hν : Small ν) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ (x : K) (k : ℕ), ‖c x * ν ^ k‖ ≤ C * (‖x‖ * r ^ k) := by sorry
