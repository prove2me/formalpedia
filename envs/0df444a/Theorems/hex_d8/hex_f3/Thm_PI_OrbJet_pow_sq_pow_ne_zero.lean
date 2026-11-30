-- Prove2me | Theorems.hex_d8.hex_f3.Thm_PI_OrbJet_pow_sq_pow_ne_zero
-- name    : PI.OrbJet.pow_sq_pow_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:39.360207+00:00
-- url     : https://prove2.me/theorems/d8f354e8-2378-53d0-93b9-90502d15ff99
-- title:
--   Orb Jet: pow sq pow ne zero
-- statement:
--   The Orb Jet construction uses the pow sq pow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L48-L48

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

theorem PI.OrbJet.pow_sq_pow_ne_zero (p : ℕ) [hp : Fact p.Prime] (e : ℕ) : (p ^ 2) ^ e ≠ 0 := by sorry
