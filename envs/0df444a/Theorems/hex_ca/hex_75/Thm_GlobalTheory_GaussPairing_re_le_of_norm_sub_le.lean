-- Prove2me | Theorems.hex_ca.hex_75.Thm_GlobalTheory_GaussPairing_re_le_of_norm_sub_le
-- name    : GlobalTheory.GaussPairing.re_le_of_norm_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:39.709522+00:00
-- url     : https://prove2.me/theorems/ca756a56-f3c3-5cec-bcf3-2054f4469bfd
-- title:
--   Gauss Pairing: re le of norm sub le
-- statement:
--   The Gauss Pairing construction uses the re le of norm sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L48-L57

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.GaussPairing.re_le_of_norm_sub_le {B B' : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ}
    (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)) (hB' : ‖B' - B‖ ≤ ε / 2) (x : V) :
    (B' x x).re ≤ -(ε / 2 * ‖x‖ ^ 2) := by sorry
