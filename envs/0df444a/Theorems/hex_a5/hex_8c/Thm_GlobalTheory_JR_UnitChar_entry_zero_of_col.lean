-- Prove2me | Theorems.hex_a5.hex_8c.Thm_GlobalTheory_JR_UnitChar_entry_zero_of_col
-- name    : GlobalTheory.JR.UnitChar.entry_zero_of_col
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:22.507181+00:00
-- url     : https://prove2.me/theorems/a58c10ae-d304-5c64-956d-9bea55df7bd2
-- title:
--   Unit Char: entry zero of col
-- statement:
--   The Unit Char construction uses the entry zero of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L85-L89

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]

theorem GlobalTheory.JR.UnitChar.entry_zero_of_col (g : unitaryGroup (Fin r) E) {i k : Fin r} (hik : i ≠ k)
    (hi : col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) : (g : Matrix (Fin r) (Fin r) E) i k = 0 := by sorry
