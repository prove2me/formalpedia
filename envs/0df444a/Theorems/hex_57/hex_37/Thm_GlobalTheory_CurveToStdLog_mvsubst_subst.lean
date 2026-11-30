-- Prove2me | Theorems.hex_57.hex_37.Thm_GlobalTheory_CurveToStdLog_mvsubst_subst
-- name    : GlobalTheory.CurveToStdLog.mvsubst_subst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:36:40.167138+00:00
-- url     : https://prove2.me/theorems/5737a858-0fab-56c1-9506-9a520a9ef750
-- title:
--   Curve To Std Log: mvsubst subst
-- statement:
--   The Curve To Std Log construction uses the mvsubst subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralSubst.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralSubst.lean#L14-L18

import Mathlib
import Definitions.hex_4b.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_VandermondeConjugatePrimes
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_22.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.VandermondeConjugatePrimes
open GlobalTheory GlobalTheory.CurveToStdLog
open MvPowerSeries
variable {l : ℕ} [Fact l.Prime] {κ κ' : Type}

theorem GlobalTheory.CurveToStdLog.mvsubst_subst {a : κ → MvPowerSeries κ' ℂ_[l]} (ha : HasSubst a) {b : MvPowerSeries κ ℂ_[l]}
    (hb : constantCoeff b = 0) (f : PowerSeries ℂ_[l]) :
    MvPowerSeries.subst a (f.subst b : MvPowerSeries κ ℂ_[l]) = f.subst (MvPowerSeries.subst a b) := by sorry
