-- Prove2me | Theorems.hex_a3.hex_7d.Thm_GlobalTheory_lseries_shift_twist
-- name    : GlobalTheory.lseries_shift_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:26.272554+00:00
-- url     : https://prove2.me/theorems/a37d3b28-9b97-4a90-ac2d-75a79386d413
-- title:
--   Global Theory: lseries shift twist
-- statement:
--   The Global Theory construction uses the lseries shift twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesShiftTwist.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesShiftTwist.lean#L6-L26

import Mathlib
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory

theorem GlobalTheory.lseries_shift_twist (e : ℕ) (ψ g : ℕ → ℂ) (s : ℝ) (he : 1 ≤ e) :
    LSeries (fun n : ℕ => ψ n * (n : ℂ) ^ (e - 1) * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) =
      LSeries (fun n => ψ n * g n) ((e + 1 : ℝ) + s : ℝ) := by sorry
