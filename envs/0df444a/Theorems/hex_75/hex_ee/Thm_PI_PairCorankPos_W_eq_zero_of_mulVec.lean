-- Prove2me | Theorems.hex_75.hex_ee.Thm_PI_PairCorankPos_W_eq_zero_of_mulVec
-- name    : PI.PairCorankPos.W.eq_zero_of_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:19.113467+00:00
-- url     : https://prove2.me/theorems/75ee79a9-069e-4315-9961-a2b30e09623a
-- title:
--   W: eq zero of mul Vec
-- statement:
--   The W construction uses the eq zero of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/EqZeroOfMulVec.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/EqZeroOfMulVec.lean#L53-L60

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.PairCorankPos.W.eq_zero_of_mulVec {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n E) (v : n → E)
    (hA : A.det ≠ 0) (h : A *ᵥ v = 0) : v = 0 := by sorry
