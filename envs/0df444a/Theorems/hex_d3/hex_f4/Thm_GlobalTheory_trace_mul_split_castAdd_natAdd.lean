-- Prove2me | Theorems.hex_d3.hex_f4.Thm_GlobalTheory_trace_mul_split_castAdd_natAdd
-- name    : GlobalTheory.trace_mul_split_castAdd_natAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:26.81412+00:00
-- url     : https://prove2.me/theorems/d3f4ad6c-f4d4-5f4b-9287-ab0456f079e3
-- title:
--   Global Theory: trace mul split cast Add nat Add
-- statement:
--   The Global Theory construction uses the trace mul split cast Add nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierFlatCharacterDatumFiniteField.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierFlatCharacterDatumFiniteField.lean#L76-L79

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

theorem GlobalTheory.trace_mul_split_castAdd_natAdd (y : Matrix (Fin r) (Fin (r + t)) k) (u : Matrix (Fin (r + t)) (Fin r) k) :
    trace (y * u) = trace (y.submatrix id (Fin.castAdd t) * u.submatrix (Fin.castAdd t) id) +
      trace (y.submatrix id (Fin.natAdd r) * u.submatrix (Fin.natAdd r) id) := by sorry
