-- Prove2me | Theorems.hex_5e.hex_f1.Thm_PI_OrbJet_OJ_applyAt0_eq_zero_of_order
-- name    : PI.OrbJet.OJ.applyAt0_eq_zero_of_order
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:29.043129+00:00
-- url     : https://prove2.me/theorems/5ef1cd46-4f4e-5066-b3fd-3cb720e3a673
-- title:
--   OJ: apply At0 eq zero of order
-- statement:
--   The OJ construction uses the apply At0 eq zero of order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ApplyAt0EqZeroOfOrder.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ApplyAt0EqZeroOfOrder.lean#L57-L66

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_fc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ApplyAt0EqZeroOfOrder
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
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyAt0_eq_zero_of_order (T : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (XZ Lt N0 N1) ℤ)
    (h : (P.totalDegree : ℕ∞) < T.order) : applyAt0 N0 N1 l T P = 0 := by sorry
