-- Prove2me | Theorems.hex_66.hex_ea.Thm_PI_OrbJet_AO_subst_log_jet_monomial
-- name    : PI.OrbJet.AO.subst_log_jet_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:41.469762+00:00
-- url     : https://prove2.me/theorems/66eaf031-fb17-5d91-a61f-01934677c1ca
-- title:
--   AO: subst log jet monomial
-- statement:
--   The AO construction uses the subst log jet monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L99-L105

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

theorem PI.OrbJet.AO.subst_log_jet_monomial (N0 N1 : ℕ) (c ep sg : ℂ_[p]) (hc : c ≠ 0) (be : MvPowerSeries (ZMod 2) ℂ_[p])
    (j : ZMod 1 × Fin N0 × Fin N1 →₀ ℕ) :
    subst (fun v : ZMod 1 × Fin N0 × Fin N1 => C c * jetLogG p 1 v) (T1 N0 N1 c ep sg be j) =
      monomial j 1 * Y1 N0 N1 ep sg be := by sorry
