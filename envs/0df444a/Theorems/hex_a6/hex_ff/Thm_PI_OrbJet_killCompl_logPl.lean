-- Prove2me | Theorems.hex_a6.hex_ff.Thm_PI_OrbJet_killCompl_logPl
-- name    : PI.OrbJet.killCompl_logPl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:37.507162+00:00
-- url     : https://prove2.me/theorems/a6ff8409-174d-53e9-8744-0f4e4b515cea
-- title:
--   Orb Jet: kill Compl log Pl
-- statement:
--   The Orb Jet construction uses the kill Compl log Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L88-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L88-L117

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

theorem PI.OrbJet.killCompl_logPl (p : ℕ) [Fact p.Prime] (hn : nP D p = 1) {N0 N1 : ℕ} (z : Pl D)
    (v : Pl D × Fin N0 × Fin N1) :
    killCompl (embOne z N0 N1) (logPl D p v) =
      if v.1 = z then jetLogG p 1 ((0 : ZMod 1), v.2) else 0 := by sorry
