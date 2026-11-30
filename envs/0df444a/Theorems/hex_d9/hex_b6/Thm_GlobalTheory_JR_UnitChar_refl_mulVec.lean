-- Prove2me | Theorems.hex_d9.hex_b6.Thm_GlobalTheory_JR_UnitChar_refl_mulVec
-- name    : GlobalTheory.JR.UnitChar.refl_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:39.061783+00:00
-- url     : https://prove2.me/theorems/d9b6ab0b-bd57-5c38-b10f-3defb9dbdf4f
-- title:
--   Unit Char: refl mul Vec
-- statement:
--   The Unit Char construction uses the refl mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L63-L68

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_cd.hex_4c.Thm_GlobalTheory_UnitWitt_refl_mulVec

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

theorem GlobalTheory.JR.UnitChar.refl_mulVec (w : Fin r → E) (a : E) (ha : a ≠ 0) (hN : star w ⬝ᵥ w = a + star a) (u : Fin r → E) :
    ((refl w a ha hN : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ u = u - (a⁻¹ * (star w ⬝ᵥ u)) • w := by sorry
