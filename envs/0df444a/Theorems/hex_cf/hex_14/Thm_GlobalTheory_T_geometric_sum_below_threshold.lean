-- Prove2me | Theorems.hex_cf.hex_14.Thm_GlobalTheory_T_geometric_sum_below_threshold
-- name    : GlobalTheory.T.geometric_sum_below_threshold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:23.601587+00:00
-- url     : https://prove2.me/theorems/cf14caf5-8ba1-5fc0-8279-8908c12b3a1c
-- title:
--   T: geometric sum below threshold
-- statement:
--   The T construction uses the geometric sum below threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeometricSumBelowThresholdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeometricSumBelowThresholdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_cd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThresholdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.geometric_sum_below_threshold : ∀ (q s Y : ℝ), 1 < q → 0 < s → 0 < Y → (∑' n : ℤ, (if q ^ n ≤ Y then ENNReal.ofReal (q ^ (s * (n : ℝ))) else 0)) ≤ ENNReal.ofReal (Y ^ s / (1 - q ^ (-s))) := by sorry
