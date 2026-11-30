-- Prove2me | Theorems.hex_6a.hex_96.Thm_GlobalTheory_ZeroCells_one_le_abs_sub_of_floor
-- name    : GlobalTheory.ZeroCells.one_le_abs_sub_of_floor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:20.617806+00:00
-- url     : https://prove2.me/theorems/6a962661-0f61-55fe-9738-ecb4675dbac7
-- title:
--   Zero Cells: one le abs sub of floor
-- statement:
--   The Zero Cells construction uses the one le abs sub of floor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLe.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLe.lean#L10-L27

import Mathlib
import Definitions.hex_fe.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardSpacedDetectedLe
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaZeroDetect
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ZeroCells

theorem GlobalTheory.ZeroCells.one_le_abs_sub_of_floor {x y : ℝ} (hne : ⌊x⌋ ≠ ⌊y⌋) (hpar : ⌊x⌋ % 2 = ⌊y⌋ % 2) :
    1 ≤ |x - y| := by sorry
