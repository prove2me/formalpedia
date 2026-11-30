-- Prove2me | Theorems.hex_9c.hex_99.Thm_GlobalTheory_ConvSer_TowerNorm_prod_range_mul
-- name    : GlobalTheory.ConvSer.TowerNorm.prod_range_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:49.589748+00:00
-- url     : https://prove2.me/theorems/9c99b3d0-511e-4fe7-add0-a9f17c7c6491
-- title:
--   Tower Norm: prod range mul
-- statement:
--   The Tower Norm construction uses the prod range mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormFormalGroupHeightOneTorsionTower.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormFormalGroupHeightOneTorsionTower.lean#L31-L39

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

theorem GlobalTheory.ConvSer.TowerNorm.prod_range_mul (g : ℕ → ℝ) (N b : ℕ) :
    ∏ j ∈ Finset.range (N * b), g j =
      ∏ a ∈ Finset.range N, ∏ c ∈ Finset.range b, g (a + N * c) := by sorry
