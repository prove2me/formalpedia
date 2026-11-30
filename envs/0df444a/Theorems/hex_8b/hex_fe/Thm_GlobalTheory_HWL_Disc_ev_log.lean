-- Prove2me | Theorems.hex_8b.hex_fe.Thm_GlobalTheory_HWL_Disc_ev_log
-- name    : GlobalTheory.HWL.Disc.ev_log
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:17:35.942682+00:00
-- url     : https://prove2.me/theorems/8bfead74-bc07-56e8-8191-10fa2cc8ef74
-- title:
--   Disc: ev log
-- statement:
--   The Disc construction uses the ev log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L264-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L264-L290

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]
variable [CharZero K]

theorem GlobalTheory.HWL.Disc.ev_log (hn : ∀ m : ℕ, ‖(m : K)⁻¹‖ ≤ m) {ζ : K} (hζ : ‖ζ - 1‖ < 1) {n : ℕ} (hn0 : n ≠ 0) (h1 : ζ ^ n = 1) :
    Ev (C ζ * exp K - 1) (lg K) X := by sorry
