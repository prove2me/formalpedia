-- Prove2me | Theorems.hex_48.hex_c8.Thm_GlobalTheory_PlaneSplit_dual_ne_bot
-- name    : GlobalTheory.PlaneSplit.dual_ne_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:16:25.746144+00:00
-- url     : https://prove2.me/theorems/48c8e339-edb3-5bea-a7ca-25043e907bc9
-- title:
--   Plane Split: dual ne bot
-- statement:
--   The Plane Split construction uses the dual ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L70-L76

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

theorem GlobalTheory.PlaneSplit.dual_ne_bot (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t)) : N ≠ ⊥ := by sorry
