-- Prove2me | Theorems.hex_85.hex_7c.Thm_PI_OrbJet_OrbW_killCompl_orbX_off
-- name    : PI.OrbJet.OrbW.killCompl_orbX_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:55.806253+00:00
-- url     : https://prove2.me/theorems/857c0dc3-17cc-5e67-9a88-0ec612f76fc1
-- title:
--   Orb W: kill Compl orb X off
-- statement:
--   The Orb W construction uses the kill Compl orb X off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L87-L95

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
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
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
variable {σ τ υ R : Type*} [CommRing R]

theorem PI.OrbJet.OrbW.killCompl_orbX_off (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (R : Finset (Pl D)) (hR : IsReps D p R)
    {r r' : Pl D} (hr : r ∈ R) (hr' : r' ∈ R) (hne : r' ≠ r) (s : ZMod (nP D p)) (a : Fin N0) (b : Fin N1) :
    killCompl (orbEmb D p r (Fin N0 × Fin N1))
      (X (orbMap D p r' s, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) = 0 := by sorry
