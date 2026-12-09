-- Prove2me | Theorems.hex_87.hex_ff.Thm_GlobalTheory_T_inverse_series_formalGroup_iso_integral
-- name    : GlobalTheory.T.inverse_series_formalGroup_iso_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:35:20.576815+00:00
-- url     : https://prove2.me/theorems/87fff42a-1570-57a8-97f5-7db480e1943e
-- title:
--   T: inverse series formal Group iso integral
-- statement:
--   The T construction uses the inverse series formal Group iso integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InverseSeriesFormalGroupIsoIntegralStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InverseSeriesFormalGroupIsoIntegralStatement.lean#L5-L6

import Mathlib
import Definitions.hex_c4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegral
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inverse_series_formalGroup_iso_integral : ∀ (l : ℕ) [Fact l.Prime] (g : Formalism.MainNotions.GL3Theta.G1 l), g.Ok → ∀ (hLT : Formalism.L2.G.Pend.LTIso g) (n : ℕ), ‖PowerSeries.coeff n (Formalism.L2.KerInert.BeCob.vLT hLT)‖ ≤ 1 := by sorry
