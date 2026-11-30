-- Prove2me | Theorems.hex_75.hex_74.Thm_GlobalTheory_ConvSer_TowerNorm_norm_natCast_eq_one
-- name    : GlobalTheory.ConvSer.TowerNorm.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:48:53.126045+00:00
-- url     : https://prove2.me/theorems/757408fb-89a0-4443-9a0c-51bf13ab8134
-- title:
--   Tower Norm: norm nat Cast eq one
-- statement:
--   The Tower Norm construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormFormalGroupHeightOneTorsionTower.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormFormalGroupHeightOneTorsionTower.lean#L14-L29

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZerosStatement
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesPropertiesStatement
import Definitions.hex_7e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrderStatement
import Definitions.hex_ba.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesEvalOpenDiscPropertiesStatement
import Definitions.hex_fe.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormFormalGroupHeightOneTorsionTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.TowerNorm

theorem GlobalTheory.ConvSer.TowerNorm.norm_natCast_eq_one {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (h : ‖(p : K)‖ < 1) {j : ℕ} (hj : ¬ p ∣ j) : ‖(j : K)‖ = 1 := by sorry
