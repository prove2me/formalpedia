-- Prove2me | Theorems.hex_c7.hex_11.Thm_PI_SqPairLocal_cj_surj
-- name    : PI.SqPairLocal.cj_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:24:32.743947+00:00
-- url     : https://prove2.me/theorems/c711706a-ae4e-5780-b9a3-b48f1f5d3e0c
-- title:
--   Sq Pair Local: cj surj
-- statement:
--   The Sq Pair Local construction uses the cj surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/IsMaximalComapCj.lean#L97-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/IsMaximalComapCj.lean#L97-L97

import Mathlib
import Definitions.hex_77.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOfSteps
import Definitions.hex_1c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_IsMaximalComapCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.SqPairLocal
open PI.SqPair Formalism.L2.PairingIndexBounds.Eq.SqG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}

theorem PI.SqPairLocal.cj_surj : Function.Surjective (cj E) := by sorry
