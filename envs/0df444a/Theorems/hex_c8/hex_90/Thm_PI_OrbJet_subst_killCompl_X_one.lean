-- Prove2me | Theorems.hex_c8.hex_90.Thm_PI_OrbJet_subst_killCompl_X_one
-- name    : PI.OrbJet.subst_killCompl_X_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:05.612764+00:00
-- url     : https://prove2.me/theorems/c89000b3-1b9b-5609-85c5-be9678b2fbd9
-- title:
--   Orb Jet: subst kill Compl X one
-- statement:
--   The Orb Jet construction uses the subst kill Compl X one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitRestrictionDegreeOne/Lemmas.lean#L38-L46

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

theorem PI.OrbJet.subst_killCompl_X_one (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D)
    {B : ZMod 1 × Fin N0 × Fin N1 → MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p]} (hB : HasSubst B)
    (v : Pl D × Fin N0 × Fin N1) :
    subst B (killCompl (embOne z N0 N1) (X v : MvPowerSeries _ ℂ_[p])) =
      if v.1 = z then B ((0 : ZMod 1), v.2) else 0 := by sorry
