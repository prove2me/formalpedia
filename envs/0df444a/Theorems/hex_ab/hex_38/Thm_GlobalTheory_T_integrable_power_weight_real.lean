-- Prove2me | Theorems.hex_ab.hex_38.Thm_GlobalTheory_T_integrable_power_weight_real
-- name    : GlobalTheory.T.integrable_power_weight_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:20.473098+00:00
-- url     : https://prove2.me/theorems/ab383243-c283-567c-8a52-2773fcf185de
-- title:
--   T: integrable power weight real
-- statement:
--   The T construction uses the integrable power weight real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightRealStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrablePowerWeightRealStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightReal
import Mathlib
import Definitions.hex_ff.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_power_weight_real : ∀ (r N : ℝ), -1 < r → r + 1 < N → MeasureTheory.Integrable (fun x : ℝ => |x| ^ r * (1 + |x|) ^ (-N)) := by sorry
