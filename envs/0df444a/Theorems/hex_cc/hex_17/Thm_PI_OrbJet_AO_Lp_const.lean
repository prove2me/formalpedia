-- Prove2me | Theorems.hex_cc.hex_17.Thm_PI_OrbJet_AO_Lp_const
-- name    : PI.OrbJet.AO.Lp_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:04:32.946052+00:00
-- url     : https://prove2.me/theorems/cc176cee-e821-4eb6-8604-7b11efa30f1f
-- title:
--   AO: Lp const
-- statement:
--   The AO construction uses the Lp const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/LogInv.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/LogInv.lean#L18-L20

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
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
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AO.Lp_const : PowerSeries.constantCoeff (Lp p) = 0 := by sorry
