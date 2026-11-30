-- Prove2me | Theorems.hex_53.hex_10.Thm_GlobalTheory_PlaneSplit_int_star
-- name    : GlobalTheory.PlaneSplit.int_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:45:49.228332+00:00
-- url     : https://prove2.me/theorems/531046e9-9cf4-4712-aaef-21b0f697dc3c
-- title:
--   Plane Split: int star
-- statement:
--   The Plane Split construction uses the int star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L11-L12

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]
omit [NumberField E]

theorem GlobalTheory.PlaneSplit.int_star {x : E} (hx : IsIntegral ℤ x) : IsIntegral ℤ (star x) := by sorry
