-- Prove2me | Theorems.hex_c0.hex_6c.Thm_GlobalTheory_GaussPairing_norm_evalDiag_le
-- name    : GlobalTheory.GaussPairing.norm_evalDiag_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:38.392208+00:00
-- url     : https://prove2.me/theorems/c06c3f96-6326-5712-891c-7bef00206909
-- title:
--   Gauss Pairing: norm eval Diag le
-- statement:
--   The Gauss Pairing construction uses the norm eval Diag le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean#L18-L20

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

theorem GlobalTheory.GaussPairing.norm_evalDiag_le (x : V) : ‖evalDiag x‖ ≤ ‖x‖ * ‖x‖ := by sorry
