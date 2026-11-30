-- Prove2me | Theorems.hex_62.hex_4e.Thm_PI_OrbJet_OrbW_hasSubst_log
-- name    : PI.OrbJet.OrbW.hasSubst_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:53.176448+00:00
-- url     : https://prove2.me/theorems/624e2c87-7cf0-5b73-84d7-7da10a5bea18
-- title:
--   Orb W: has Subst log
-- statement:
--   The Orb W construction uses the has Subst log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/RestrictedJetEquation.lean#L14-L15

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

theorem PI.OrbJet.OrbW.hasSubst_log (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} :
    HasSubst (logPl D p (β := Fin N0 × Fin N1)) := by sorry
