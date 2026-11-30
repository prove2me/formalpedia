-- Prove2me | Theorems.hex_ca.hex_9f.Thm_PI_OrbJet_AO_prod_monomial_one
-- name    : PI.OrbJet.AO.prod_monomial_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:23.058274+00:00
-- url     : https://prove2.me/theorems/ca9fcb7f-3413-52bb-b133-d12738b942c0
-- title:
--   AO: prod monomial one
-- statement:
--   The AO construction uses the prod monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L42-L47

import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
import Definitions.hex_6f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdMonomialOne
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
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
variable {σ τ υ : Type*}

theorem PI.OrbJet.AO.prod_monomial_one {ι : Type*} (s : Finset ι) (d : ι → τ →₀ ℕ) :
    ∏ i ∈ s, monomial (d i) (1 : ℂ_[p]) = monomial (∑ i ∈ s, d i) 1 := by sorry
