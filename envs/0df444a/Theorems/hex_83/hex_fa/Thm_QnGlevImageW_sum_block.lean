-- Prove2me | Theorems.hex_83.hex_fa.Thm_QnGlevImageW_sum_block
-- name    : QnGlevImageW.sum_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:22:36.208992+00:00
-- url     : https://prove2.me/theorems/83fa84c6-e0fd-4726-a86a-b550be7faef8
-- title:
--   Qn Glev Image W: sum block
-- statement:
--   The Qn Glev Image W construction uses the sum block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L26-L40

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q

theorem QnGlevImageW.sum_block (k i r' : ℕ) (f : Fin (2 * (i + r') + k + 1) → ℂ)
    (hf : ∀ x : Fin (2 * (i + r') + k + 1), ¬(i ≤ x.val ∧ x.val < 2 * r' + k + 1 + i) → f x = 0) :
    ∑ x, f x = ∑ x' : Fin (2 * r' + k + 1), f (levPos k i r' x') := by sorry
