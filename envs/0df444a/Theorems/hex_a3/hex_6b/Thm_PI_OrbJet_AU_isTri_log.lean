-- Prove2me | Theorems.hex_a3.hex_6b.Thm_PI_OrbJet_AU_isTri_log
-- name    : PI.OrbJet.AU.isTri_log
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:27:39.614203+00:00
-- url     : https://prove2.me/theorems/a36b1213-3454-46bf-9849-dd812584aaf0
-- title:
--   AU: is Tri log
-- statement:
--   The AU construction uses the is Tri log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/JetTdegEqDegree.lean#L92-L96

import Definitions.hex_6c.hex_2d.Def_Formalism_PeriodIntegrals_OrbAddUp
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_13.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_SolvableEquivalenceOfBaseChange
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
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
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared

theorem PI.OrbJet.AU.isTri_log (D : D7) (p : ℕ) [Fact p.Prime] {β : Type} [Finite β] (ep : ℂ_[p]) :
    Tri.IsTri ep (fun v : Pl D × β => C ep * logPl D p v) := by sorry
