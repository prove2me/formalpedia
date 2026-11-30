-- Prove2me | Theorems.hex_da.hex_f6.Thm_PI_OrbJet_OJ_sumFinsupp_add
-- name    : PI.OrbJet.OJ.sumFinsupp_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:48.070077+00:00
-- url     : https://prove2.me/theorems/daf667e9-24b6-5981-ab7e-83b1f788a9d8
-- title:
--   OJ: sum Finsupp add
-- statement:
--   The OJ construction uses the sum Finsupp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L163-L167

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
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

theorem PI.OrbJet.OJ.sumFinsupp_add (μ μ' : XZ Lt N0 N1 →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (μ + μ') =
      ((Finsupp.sumFinsuppEquivProdFinsupp μ).1 + (Finsupp.sumFinsuppEquivProdFinsupp μ').1,
        (Finsupp.sumFinsuppEquivProdFinsupp μ).2 + (Finsupp.sumFinsuppEquivProdFinsupp μ').2) := by sorry
