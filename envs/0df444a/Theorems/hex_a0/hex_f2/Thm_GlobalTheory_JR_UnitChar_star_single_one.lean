-- Prove2me | Theorems.hex_a0.hex_f2.Thm_GlobalTheory_JR_UnitChar_star_single_one
-- name    : GlobalTheory.JR.UnitChar.star_single_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:42.117957+00:00
-- url     : https://prove2.me/theorems/a0f242e7-699b-5ca1-ac6a-7907c2a3638f
-- title:
--   Unit Char: star single one
-- statement:
--   The Unit Char construction uses the star single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L96-L97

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

theorem GlobalTheory.JR.UnitChar.star_single_one (k : Fin r) : star (Pi.single k (1 : E) : Fin r → E) = Pi.single k 1 := by sorry
