-- Prove2me | Theorems.hex_cf.hex_15.Thm_GlobalTheory_UnitaryMinor_norm_det_submatrix_le_one
-- name    : GlobalTheory.UnitaryMinor.norm_det_submatrix_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:16:52.213711+00:00
-- url     : https://prove2.me/theorems/cf153981-6593-5ecc-b2f3-8b55c925eab9
-- title:
--   Unitary Minor: norm det submatrix le one
-- statement:
--   The Unitary Minor construction uses the norm det submatrix le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMinorLeOneAndHadamardColumns.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMinorLeOneAndHadamardColumns.lean#L22-L38

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_9f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMinorLeOneAndHadamardColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UnitaryMinor

theorem GlobalTheory.UnitaryMinor.norm_det_submatrix_le_one (n s : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (I J : Fin s → Fin n) : ‖(u.1.submatrix I J).det‖ ≤ 1 := by sorry
