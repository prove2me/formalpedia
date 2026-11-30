-- Prove2me | Theorems.hex_a1.hex_e6.Thm_GlobalTheory_UpperUnipotentMul_isUpUni_mul
-- name    : GlobalTheory.UpperUnipotentMul.isUpUni_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:36:37.786372+00:00
-- url     : https://prove2.me/theorems/a1e64b7f-f307-4387-ab83-f58e1ef23854
-- title:
--   Upper Unipotent Mul: is Up Uni mul
-- statement:
--   The Upper Unipotent Mul construction uses the is Up Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMul.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMul.lean#L7-L23

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UpperUnipotentMul
open Matrix

theorem GlobalTheory.UpperUnipotentMul.isUpUni_mul {K : Type} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hA : Formalism.MainNotions.S.IsUpUni A) (hB : Formalism.MainNotions.S.IsUpUni B) : Formalism.MainNotions.S.IsUpUni (A * B) := by sorry
