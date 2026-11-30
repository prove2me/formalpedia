-- Prove2me | Theorems.hex_58.hex_14.Thm_GlobalTheory_DeterminantRealSandwich_det_rowAct
-- name    : GlobalTheory.DeterminantRealSandwich.det_rowAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:05:19.071141+00:00
-- url     : https://prove2.me/theorems/58144fe3-7847-52b5-a283-d8a75de9237e
-- title:
--   Determinant Real Sandwich: det row Act
-- statement:
--   The Determinant Real Sandwich construction uses the det row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetRealSandwich.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetRealSandwich.lean#L13-L17

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeterminantRealSandwich
open Matrix

theorem GlobalTheory.DeterminantRealSandwich.det_rowAct {j : ℕ} (C : Matrix (Fin j) (Fin j) ℂ) :
    LinearMap.det (rowAct C) = C.det ^ j := by sorry
