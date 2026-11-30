-- Prove2me | Theorems.hex_83.hex_eb.Thm_QnGlevImageW_hpk_partner
-- name    : QnGlevImageW.hpk_partner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:23:13.159472+00:00
-- url     : https://prove2.me/theorems/83eb397a-7170-443a-8342-3e781b05a58f
-- title:
--   Qn Glev Image W: hpk partner
-- statement:
--   The Qn Glev Image W construction uses the hpk partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelImageArithmetic/GlevImageOf.lean#L50-L58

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

theorem QnGlevImageW.hpk_partner (k i r' : ℕ) (X p : Fin (2 * (i + r') + k + 1)) (hXv : X.val = 2 * (i + r') + k - p.val)
    (hp : ¬(i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i)) (y : Fin (2 * (i + r') + k + 1)) :
    Hpk k (i + r') X y = if y = p then 1 else 0 := by sorry
