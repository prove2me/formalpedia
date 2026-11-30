-- Prove2me | Theorems.hex_bf.hex_d9.Thm_P2M_PI_OrbJet_AO_rename_subst__15b54e497d38
-- name    : P2M_PI_OrbJet_AO_rename_subst__15b54e497d38
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:10:09.724069+00:00
-- url     : https://prove2.me/theorems/bfd985d2-571d-5792-8ed8-05eb4ed65840
-- title:
--   P2 M PI Orb Jet AO rename subst  15b54e497d38: P2 M PI Orb Jet AO rename subst  15b54e497d38
-- statement:
--   The P2 M PI Orb Jet AO rename subst  15b54e497d38 construction uses the P2 M PI Orb Jet AO rename subst  15b54e497d38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L15-L19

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

theorem P2M_PI_OrbJet_AO_rename_subst__15b54e497d38 (e : σ ↪ τ) {a : υ → MvPowerSeries σ ℂ_[p]} (ha : HasSubst a)
    (f : MvPowerSeries υ ℂ_[p]) :
    rename e (subst a f) = subst (fun s => rename e (a s)) f := by sorry

alias «PI».«OrbJet».«AO».«rename_subst'» := P2M_PI_OrbJet_AO_rename_subst__15b54e497d38
