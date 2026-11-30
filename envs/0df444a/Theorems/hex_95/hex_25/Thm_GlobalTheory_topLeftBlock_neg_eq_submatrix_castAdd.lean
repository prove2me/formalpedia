-- Prove2me | Theorems.hex_95.hex_25.Thm_GlobalTheory_topLeftBlock_neg_eq_submatrix_castAdd
-- name    : GlobalTheory.topLeftBlock_neg_eq_submatrix_castAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:22.170716+00:00
-- url     : https://prove2.me/theorems/95257d82-1ccf-5fa9-a1f7-9f55a421ac0a
-- title:
--   Global Theory: top Left Block neg eq submatrix cast Add
-- statement:
--   The Global Theory construction uses the top Left Block neg eq submatrix cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierFlatCharacterDatumFiniteField.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierFlatCharacterDatumFiniteField.lean#L60-L62

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixGaussSumSingularAndInvertible
import Definitions.hex_1c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexMatrixGaussSumNormIntegralGaloisStatement
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierFlatCharacterDatumFiniteField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.IndefR.Datum
open Classical
open GlobalTheory
variable {k : Type} [Field k] {r t : ℕ}

theorem GlobalTheory.topLeftBlock_neg_eq_submatrix_castAdd (y : Matrix (Fin r) (Fin (r + t)) k) :
    topL r (-y) = -(y.submatrix id (Fin.castAdd t)) := by sorry
