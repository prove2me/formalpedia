-- Prove2me | Theorems.hex_8d.hex_a2.Thm_GlobalTheory_UnitaryMinor_unitary_minor_and_hadamard
-- name    : GlobalTheory.UnitaryMinor.unitary_minor_and_hadamard
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:16:53.705616+00:00
-- url     : https://prove2.me/theorems/8da25394-a2cb-576c-8980-69eb227ef551
-- title:
--   Unitary Minor: unitary minor and hadamard
-- statement:
--   The Unitary Minor construction uses the unitary minor and hadamard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMinorLeOneAndHadamardColumns.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMinorLeOneAndHadamardColumns.lean#L40-L45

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

theorem GlobalTheory.UnitaryMinor.unitary_minor_and_hadamard :
    (∀ (n s : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) (I J : Fin s → Fin n),
      ‖(u.1.submatrix I J).det‖ ≤ 1) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ),
      ‖M.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖M i j‖ ^ 2 := by sorry
