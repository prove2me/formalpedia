-- Prove2me | Theorems.hex_68.hex_8a.Thm_P2M_PI_OrbJet_backPl__e65efa77ee78
-- name    : P2M_PI_OrbJet_backPl__e65efa77ee78
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:46.872039+00:00
-- url     : https://prove2.me/theorems/688a26d5-d719-5c2d-8a6e-392b492dd9c4
-- title:
--   P2 M PI Orb Jet back Pl  e65efa77ee78: P2 M PI Orb Jet back Pl  e65efa77ee78
-- statement:
--   The P2 M PI Orb Jet back Pl  e65efa77ee78 construction uses the P2 M PI Orb Jet back Pl  e65efa77ee78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L72-L73

import Definitions.hex_71.hex_06.Def_Formalism_PeriodIntegrals_OrbRestrOne
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_af.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitRestrictionDegreeOne_Lemmas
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
open PI PI.OrbJet
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open MvPowerSeries PI.OrbShared
variable {D : D7}

theorem P2M_PI_OrbJet_backPl__e65efa77ee78 (p : ℕ) (hn : nP D p = 1) (y : Pl D) (e : ℕ) : backPl D p y e = y := by sorry

alias «PI».«OrbJet».«backPl₂» := P2M_PI_OrbJet_backPl__e65efa77ee78
