-- Prove2me | Theorems.hex_a1.hex_a7.Thm_PI_OrbJet_AU_norm_coeff_monomial_one
-- name    : PI.OrbJet.AU.norm_coeff_monomial_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:48:15.941469+00:00
-- url     : https://prove2.me/theorems/a1a714bb-ccb6-5f34-bb90-7cfbe1635654
-- title:
--   AU: norm coeff monomial one
-- statement:
--   The AU construction uses the norm coeff monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ConstantCoeffZeroOfBoundGeneral.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ConstantCoeffZeroOfBoundGeneral.lean#L57-L60

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ

theorem PI.OrbJet.AU.norm_coeff_monomial_one {σ : Type*} {l : ℕ} [Fact l.Prime] (k m : σ →₀ ℕ) :
    ‖coeff m (monomial k (1 : ℂ_[l]))‖ ≤ 1 := by sorry
