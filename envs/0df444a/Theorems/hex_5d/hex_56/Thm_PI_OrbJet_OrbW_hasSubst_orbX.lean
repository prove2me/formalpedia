-- Prove2me | Theorems.hex_5d.hex_56.Thm_PI_OrbJet_OrbW_hasSubst_orbX
-- name    : PI.OrbJet.OrbW.hasSubst_orbX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:24:42.852059+00:00
-- url     : https://prove2.me/theorems/5d56f0a8-2ec3-5d31-b964-772ba1bc61de
-- title:
--   Orb W: has Subst orb X
-- statement:
--   The Orb W construction uses the has Subst orb X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean#L97-L99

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

theorem PI.OrbJet.OrbW.hasSubst_orbX (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (r : Pl D) (a : Fin N0) (b : Fin N1) :
    HasSubst (fun s : ZMod (nP D p) =>
      (X (orbMap D p r s, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])) := by sorry
