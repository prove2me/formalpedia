-- Prove2me | Theorems.hex_9b.hex_c5.Thm_PI_OrbJet_OrbW_killCompl_logPl_emb
-- name    : PI.OrbJet.OrbW.killCompl_logPl_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:51.141871+00:00
-- url     : https://prove2.me/theorems/9bc50532-ea8a-540d-b019-e4fee29440f8
-- title:
--   Orb W: kill Compl log Pl emb
-- statement:
--   The Orb W construction uses the kill Compl log Pl emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L74-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L74-L94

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

theorem PI.OrbJet.OrbW.killCompl_logPl_emb (D : D7) (p : ℕ) [Fact p.Prime] {β : Type} (z : Pl D) (w : ZMod (nP D p) × β) :
    killCompl (orbEmb D p z β) (logPl D p (orbEmb D p z β w)) = jetLogG p (nP D p) w := by sorry
