-- Prove2me | Theorems.hex_a6.hex_0f.Thm_PI_OrbJet_AO_norm_coeff_monomial_one
-- name    : PI.OrbJet.AO.norm_coeff_monomial_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:57.45493+00:00
-- url     : https://prove2.me/theorems/a60f860d-3b5b-5408-8397-bb44733dfc22
-- title:
--   AO: norm coeff monomial one
-- statement:
--   The AO construction uses the norm coeff monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdRenameExpJetSeries.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdRenameExpJetSeries.lean#L14-L17

import Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
import Definitions.hex_2c.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdRenameExpJetSeries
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

theorem PI.OrbJet.AO.norm_coeff_monomial_one {τ : Type*} (j m : τ →₀ ℕ) :
    ‖coeff m (monomial j (1 : ℂ_[p]))‖ ≤ 1 := by sorry
