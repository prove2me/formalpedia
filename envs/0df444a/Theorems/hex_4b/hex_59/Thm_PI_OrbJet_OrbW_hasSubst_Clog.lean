-- Prove2me | Theorems.hex_4b.hex_59.Thm_PI_OrbJet_OrbW_hasSubst_Clog
-- name    : PI.OrbJet.OrbW.hasSubst_Clog
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:48.448835+00:00
-- url     : https://prove2.me/theorems/4b591d48-67db-51c1-b99b-f0d493c087ca
-- title:
--   Orb W: has Subst Clog
-- statement:
--   The Orb W construction uses the has Subst Clog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L11-L12

import Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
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

theorem PI.OrbJet.OrbW.hasSubst_Clog (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (ep : ℂ_[p]) :
    HasSubst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) := by sorry
