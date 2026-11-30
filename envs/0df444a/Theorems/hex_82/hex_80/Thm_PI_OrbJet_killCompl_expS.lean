-- Prove2me | Theorems.hex_82.hex_80.Thm_PI_OrbJet_killCompl_expS
-- name    : PI.OrbJet.killCompl_expS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:40.616451+00:00
-- url     : https://prove2.me/theorems/828099c6-2f6a-5e35-ab9b-0159f7c58174
-- title:
--   Orb Jet: kill Compl exp S
-- statement:
--   The Orb Jet construction uses the kill Compl exp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L119-L123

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

theorem PI.OrbJet.killCompl_expS {τ υ : Type*} {K : Type*} [Field K] [CharZero K] (e : υ ↪ τ)
    (f : MvPowerSeries τ K) (hf : constantCoeff f = 0) :
    killCompl e (OJ.expS K f) = OJ.expS K (killCompl e f) := by sorry
