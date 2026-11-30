-- Prove2me | Theorems.hex_81.hex_c4.Thm_PI_WeylForUWork_row_fin
-- name    : PI.WeylForUWork.row_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:55:13.953952+00:00
-- url     : https://prove2.me/theorems/81c4f736-e596-5e49-9339-0506c407c299
-- title:
--   Weyl For UWork: row fin
-- statement:
--   The Weyl For UWork construction uses the row fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaUnitary/NatWCastReal.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaUnitary/NatWCastReal.lean#L35-L51

import Mathlib
import Definitions.hex_e4.hex_b5.Def_Formalism_PeriodIntegrals_WeylForU
import Definitions.hex_c2.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylFormulaUnitary_NatWCastReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WeylForUWork
open Finset PI.UpqRep Formalism.BasicNotions

theorem PI.WeylForUWork.row_fin (n : ℕ) (a : Fin n) :
    ∏ b ∈ univ.filter (fun b : Fin n => a < b), (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) =
      ∏ j ∈ Ico ((a : ℕ) + 1) n, ((j : ℝ) - ((a : ℕ) : ℝ)) := by sorry
