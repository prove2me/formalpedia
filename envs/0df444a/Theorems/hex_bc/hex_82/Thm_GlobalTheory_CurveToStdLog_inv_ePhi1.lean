-- Prove2me | Theorems.hex_bc.hex_82.Thm_GlobalTheory_CurveToStdLog_inv_ePhi1
-- name    : GlobalTheory.CurveToStdLog.inv_ePhi1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:36:30.286364+00:00
-- url     : https://prove2.me/theorems/bc827e6d-39cf-5198-8c85-f51fd4a89e47
-- title:
--   Curve To Std Log: inv e Phi1
-- statement:
--   The Curve To Std Log construction uses the inv e Phi1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralSubst.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralSubst.lean#L54-L64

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

theorem GlobalTheory.CurveToStdLog.inv_ePhi1 (g : G1 l) (hE : PowerSeries.constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1)
    {y : MvPowerSeries κ ℂ_[l]} (hy : constantCoeff y = 0) :
    (PowerSeries.subst y (ePhi1 g.lam g.abelian₂ g.C g.wq))⁻¹ = expMv (g.phAt y) := by sorry
