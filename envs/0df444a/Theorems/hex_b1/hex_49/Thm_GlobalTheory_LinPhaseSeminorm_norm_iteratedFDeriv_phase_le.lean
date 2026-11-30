-- Prove2me | Theorems.hex_b1.hex_49.Thm_GlobalTheory_LinPhaseSeminorm_norm_iteratedFDeriv_phase_le
-- name    : GlobalTheory.LinPhaseSeminorm.norm_iteratedFDeriv_phase_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:07:21.294133+00:00
-- url     : https://prove2.me/theorems/b149ca6e-bd76-4c79-ade8-b35cbbce751d
-- title:
--   Lin Phase Seminorm: norm iterated FDeriv phase le
-- statement:
--   The Lin Phase Seminorm construction uses the norm iterated FDeriv phase le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSeminormSmulLeftLinearPhaseLe.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSeminormSmulLeftLinearPhaseLe.lean#L57-L66

import Mathlib
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open Complex
open GlobalTheory GlobalTheory.LinPhaseSeminorm

theorem GlobalTheory.LinPhaseSeminorm.norm_iteratedFDeriv_phase_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (c : ℝ) {t : ℝ} (ht : |t| ≤ 1) (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (phaseLine c t ∘ ⇑L) x‖ ≤ (2 * Real.pi * ‖L‖) ^ i := by sorry
