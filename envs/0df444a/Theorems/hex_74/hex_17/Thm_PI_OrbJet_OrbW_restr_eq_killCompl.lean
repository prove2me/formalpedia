-- Prove2me | Theorems.hex_74.hex_17.Thm_PI_OrbJet_OrbW_restr_eq_killCompl
-- name    : PI.OrbJet.OrbW.restr_eq_killCompl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:58.062667+00:00
-- url     : https://prove2.me/theorems/7417c892-6440-55d7-a52a-4a1f53c3f050
-- title:
--   Orb W: restr eq kill Compl
-- statement:
--   The Orb W construction uses the restr eq kill Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L23-L30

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

theorem PI.OrbJet.OrbW.restr_eq_killCompl (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D)
    (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) :
    restr D p z Th = killCompl (orbEmb D p z (Fin N0 × Fin N1)) Th := by sorry
