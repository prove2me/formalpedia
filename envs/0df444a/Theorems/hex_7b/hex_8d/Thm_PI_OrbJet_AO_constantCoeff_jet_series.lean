-- Prove2me | Theorems.hex_7b.hex_8d.Thm_PI_OrbJet_AO_constantCoeff_jet_series
-- name    : PI.OrbJet.AO.constantCoeff_jet_series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:53.215745+00:00
-- url     : https://prove2.me/theorems/7b8d3bf2-4a4a-5460-8611-732c360d5ace
-- title:
--   AO: constant Coeff jet series
-- statement:
--   The AO construction uses the constant Coeff jet series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L65-L67

import Definitions.hex_a8.hex_b9.Def_Formalism_PeriodIntegrals_OrbAddOne
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
import Definitions.hex_fc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ApplyAt0EqZeroOfOrder
import Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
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
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]

theorem PI.OrbJet.AO.constantCoeff_jet_series (N0 N1 : ℕ) (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod 2) ℂ_[p]) (hbe : constantCoeff be = 0) :
    constantCoeff (f1 N0 N1 ep sg be) = 0 := by sorry
