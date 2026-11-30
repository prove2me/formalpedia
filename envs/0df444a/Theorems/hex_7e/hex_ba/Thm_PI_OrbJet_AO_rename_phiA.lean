-- Prove2me | Theorems.hex_7e.hex_ba.Thm_PI_OrbJet_AO_rename_phiA
-- name    : PI.OrbJet.AO.rename_phiA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:36.708986+00:00
-- url     : https://prove2.me/theorems/7ebadb04-608e-5c58-9c2c-c108e4e392d6
-- title:
--   AO: rename phi A
-- statement:
--   The AO construction uses the rename phi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/ProdMonomialOne.lean#L33-L35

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

theorem PI.OrbJet.AO.rename_phiA [Finite σ] [Finite τ] (e : σ ↪ τ) (c : ℂ_[p]) (w : σ) :
    rename e (phiA p c w) = phiA p c (e w) := by sorry
