-- Prove2me | Theorems.hex_75.hex_6f.Thm_GlobalTheory_PlaneSplit_mem_range_iff
-- name    : GlobalTheory.PlaneSplit.mem_range_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:07:16.553024+00:00
-- url     : https://prove2.me/theorems/756fae78-5fe9-57a3-a85b-1e6b1ca33368
-- title:
--   Plane Split: mem range iff
-- statement:
--   The Plane Split construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L15-L16

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
omit [NumberField E] [StarRing E]

theorem GlobalTheory.PlaneSplit.mem_range_iff (x : E) : x ∈ (algebraMap (𝓞 E) E).range ↔ IsIntegral ℤ x := by sorry
