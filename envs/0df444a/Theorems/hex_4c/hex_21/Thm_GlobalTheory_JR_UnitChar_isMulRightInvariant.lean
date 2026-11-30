-- Prove2me | Theorems.hex_4c.hex_21.Thm_GlobalTheory_JR_UnitChar_isMulRightInvariant
-- name    : GlobalTheory.JR.UnitChar.isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:24.777203+00:00
-- url     : https://prove2.me/theorems/4c21cabf-7dcb-5ec1-bc49-509539ee0f45
-- title:
--   Unit Char: is Mul Right Invariant
-- statement:
--   The Unit Char construction uses the is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L253-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L253-L328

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
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E]

theorem GlobalTheory.JR.UnitChar.isMulRightInvariant [hU : Unram F E] (r : ℕ) (M : Meas r F E) :
    letI := M.mU; M.μU.IsMulRightInvariant := by sorry
