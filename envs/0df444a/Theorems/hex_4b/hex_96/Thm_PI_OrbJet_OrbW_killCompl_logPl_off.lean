-- Prove2me | Theorems.hex_4b.hex_96.Thm_PI_OrbJet_OrbW_killCompl_logPl_off
-- name    : PI.OrbJet.OrbW.killCompl_logPl_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:51.744028+00:00
-- url     : https://prove2.me/theorems/4b965c1a-9218-5f7f-a5a7-9bcc94e1100c
-- title:
--   Orb W: kill Compl log Pl off
-- statement:
--   The Orb W construction uses the kill Compl log Pl off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L96-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L96-L115

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet

theorem PI.OrbJet.OrbW.killCompl_logPl_off (D : D7) (p : ℕ) [Fact p.Prime] {β : Type} (z : Pl D) (v : Pl D × β)
    (hv : ¬ ∃ w, orbEmb D p z β w = v) : killCompl (orbEmb D p z β) (logPl D p v) = 0 := by sorry
