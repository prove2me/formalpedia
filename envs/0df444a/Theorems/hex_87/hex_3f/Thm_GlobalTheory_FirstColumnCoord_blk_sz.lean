-- Prove2me | Theorems.hex_87.hex_3f.Thm_GlobalTheory_FirstColumnCoord_blk_sz
-- name    : GlobalTheory.FirstColumnCoord.blk_sz
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:59:46.699256+00:00
-- url     : https://prove2.me/theorems/873f4b38-0611-5b0a-801a-913b91f201ad
-- title:
--   First Column Coord: blk sz
-- statement:
--   The First Column Coord construction uses the blk sz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L19-L19

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}

theorem GlobalTheory.FirstColumnCoord.blk_sz (h : Matrix (Fin k) (Fin k) ℂ) (R : Fin k → ℂ) (a : Fin k) : blk h R a.succ 0 = 0 := by sorry

attribute [defeq] GlobalTheory.FirstColumnCoord.blk_sz
