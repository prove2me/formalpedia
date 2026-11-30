-- Prove2me | Theorems.hex_84.hex_14.Thm_PI_FglChordFactor_Wk_add_bridge
-- name    : PI.FglChordFactor.Wk.add_bridge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:45:13.543721+00:00
-- url     : https://prove2.me/theorems/841433f3-2e27-5caa-9a6f-cea5cfc212eb
-- title:
--   Wk: add bridge
-- statement:
--   The Wk construction uses the add bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/NormDeltaWc.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalGroupChords/NormDeltaWc.lean#L51-L52

import Mathlib
import Definitions.hex_08.hex_03.Def_Formalism_PeriodIntegrals_FglChordFactor
import Definitions.hex_9b.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AddIntG
import Definitions.hex_cc.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupChords_NormDeltaWc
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
open PI PI.FglChordFactor PI.FglChordFactor.Wk

theorem PI.FglChordFactor.Wk.add_bridge {p : ℕ} [Fact p.Prime] {σ : Type*} (l ex : PowerSeries ℂ_[p]) (a b : MvPowerSeries σ ℂ_[p]) :
    add l ex a b = PI.AddIntG.add l ex a b := by sorry
