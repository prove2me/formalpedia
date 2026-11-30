-- Prove2me | Theorems.hex_a1.hex_0e.Thm_GlobalTheory_JR_UnitChar_bddPow_of_eq
-- name    : GlobalTheory.JR.UnitChar.bddPow_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:10:13.649061+00:00
-- url     : https://prove2.me/theorems/a10eb11d-1a2f-5bec-a75f-d78e47b13eb3
-- title:
--   Unit Char: bdd Pow of eq
-- statement:
--   The Unit Char construction uses the bdd Pow of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L35-L51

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

theorem GlobalTheory.JR.UnitChar.bddPow_of_eq [IsUltrametricDist E] (g : unitaryGroup (Fin r) E) (P : Matrix (Fin r) (Fin r) E) (c s : E)
    (hP : P * P = s • P) (hζ : ‖1 - c * s‖ ≤ 1) (hg : (g : Matrix (Fin r) (Fin r) E) = 1 - c • P) : BddPow g := by sorry
