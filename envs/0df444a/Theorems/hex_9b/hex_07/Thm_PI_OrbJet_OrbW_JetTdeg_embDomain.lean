-- Prove2me | Theorems.hex_9b.hex_07.Thm_PI_OrbJet_OrbW_JetTdeg_embDomain
-- name    : PI.OrbJet.OrbW.JetTdeg_embDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:47:45.479585+00:00
-- url     : https://prove2.me/theorems/9b0737aa-ad50-53a8-b152-cd4cee10b98f
-- title:
--   Orb W: Jet Tdeg emb Domain
-- statement:
--   The Orb W construction uses the Jet Tdeg emb Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/OrbEmb.lean#L70-L72

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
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
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet

theorem PI.OrbJet.OrbW.JetTdeg_embDomain {σ τ : Type*} (f : σ ↪ τ) (m : σ →₀ ℕ) : JetTdeg (embDomain f m) = JetTdeg m := by sorry
