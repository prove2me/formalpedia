-- Prove2me | Theorems.hex_c7.hex_ab.Thm_PI_OrbJet_OJ_degree_snd_le
-- name    : PI.OrbJet.OJ.degree_snd_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:50:59.859231+00:00
-- url     : https://prove2.me/theorems/c7ab1362-6f53-4316-b5b9-6db5951cee25
-- title:
--   OJ: degree snd le
-- statement:
--   The OJ construction uses the degree snd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ApplyAt0EqZeroOfOrder.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ApplyAt0EqZeroOfOrder.lean#L42-L55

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

theorem PI.OrbJet.OJ.degree_snd_le (μ : XZ Lt N0 N1 →₀ ℕ) :
    Finsupp.degree (Finsupp.sumFinsuppEquivProdFinsupp μ).2 ≤ Finsupp.degree μ := by sorry
