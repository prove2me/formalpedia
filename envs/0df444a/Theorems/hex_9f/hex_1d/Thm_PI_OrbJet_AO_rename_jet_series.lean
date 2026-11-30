-- Prove2me | Theorems.hex_9f.hex_1d.Thm_PI_OrbJet_AO_rename_jet_series
-- name    : PI.OrbJet.AO.rename_jet_series
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:00.983481+00:00
-- url     : https://prove2.me/theorems/9f1daf36-d20f-5073-baa7-3b9c42ddaff3
-- title:
--   AO: rename jet series
-- statement:
--   The AO construction uses the rename jet series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L69-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ConstantCoeffZeroOfBoundTwo.lean#L69-L84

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

theorem PI.OrbJet.AO.rename_jet_series (D : D7) (z : Pl D) (N0 N1 : ℕ) (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod 2) ℂ_[p]) :
    rename (pEmb (ptE D z) (Fin N0 × Fin N1)) (f1 N0 N1 ep sg be) =
      (sg / 2) • ∑ a : Fin N0, ∑ b : Fin N1, subst (gSub ep (z, a, b)) be := by sorry
