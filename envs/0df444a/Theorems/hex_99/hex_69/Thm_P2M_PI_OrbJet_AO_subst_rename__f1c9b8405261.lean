-- Prove2me | Theorems.hex_99.hex_69.Thm_P2M_PI_OrbJet_AO_subst_rename__f1c9b8405261
-- name    : P2M_PI_OrbJet_AO_subst_rename__f1c9b8405261
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:35:09.038956+00:00
-- url     : https://prove2.me/theorems/99699990-1b6a-4298-9282-a60bd9c124f6
-- title:
--   P2 M PI Orb Jet AO subst rename  f1c9b8405261: P2 M PI Orb Jet AO subst rename  f1c9b8405261
-- statement:
--   The P2 M PI Orb Jet AO subst rename  f1c9b8405261 construction uses the P2 M PI Orb Jet AO subst rename  f1c9b8405261 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L21-L25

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

theorem P2M_PI_OrbJet_AO_subst_rename__f1c9b8405261 (e : σ ↪ τ) {b : τ → MvPowerSeries υ ℂ_[p]} (hb : HasSubst b)
    (f : MvPowerSeries σ ℂ_[p]) :
    subst b (rename e f) = subst (fun w => b (e w)) f := by sorry

alias «PI».«OrbJet».«AO».«subst_rename'» := P2M_PI_OrbJet_AO_subst_rename__f1c9b8405261
