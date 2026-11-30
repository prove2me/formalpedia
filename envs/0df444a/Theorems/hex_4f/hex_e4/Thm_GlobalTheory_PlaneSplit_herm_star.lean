-- Prove2me | Theorems.hex_4f.hex_e4.Thm_GlobalTheory_PlaneSplit_herm_star
-- name    : GlobalTheory.PlaneSplit.herm_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:19.242195+00:00
-- url     : https://prove2.me/theorems/4fe405a6-f79e-51c8-b134-d703ad314ffd
-- title:
--   Plane Split: herm star
-- statement:
--   The Plane Split construction uses the herm star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L286-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L286-L288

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

theorem GlobalTheory.PlaneSplit.herm_star {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : Jᴴ = J) (x y : Fin n → E) :
    star (star y ⬝ᵥ (J *ᵥ x)) = star x ⬝ᵥ (J *ᵥ y) := by sorry
