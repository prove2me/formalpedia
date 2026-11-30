-- Prove2me | Theorems.hex_a7.hex_f0.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_cc_lg_add
-- name    : PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.cc_lg_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:38:29.653474+00:00
-- url     : https://prove2.me/theorems/a7f0ca73-1a22-4109-b29d-15c8b1f3091b
-- title:
--   Cube Relation Of Parallelogram: cc lg add
-- statement:
--   The Cube Relation Of Parallelogram construction uses the cc lg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CubeFormalIdentities/IsExpIntegralParallelogramOfNe.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CubeFormalIdentities/IsExpIntegralParallelogramOfNe.lean#L110-L113

import Mathlib
import Definitions.hex_ed.hex_b4.Def_Formalism_PeriodIntegrals_FglGram
import Definitions.hex_a6.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubeFormalIdentities_CoeffPowMulPowEqZero
import Definitions.hex_96.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubeFormalIdentities_IsExpIntegralParallelogramOfNe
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram
open PI.FglGram MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {σ τ : Type*}
variable {l ex : PowerSeries ℂ_[p]} (ph : PowerSeries ℂ_[p])
  (hex : PowerSeries.constantCoeff ex = 0) (hl : PowerSeries.constantCoeff l = 0)
include hl

theorem PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram.cc_lg_add (a b : MvPowerSeries σ ℂ_[p]) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    constantCoeff (lg l a + lg l b) = 0 := by sorry
