-- Prove2me | Theorems.hex_9c.hex_00.Thm_GlobalTheory_PlaneSplit_eq_span_fixed
-- name    : GlobalTheory.PlaneSplit.eq_span_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:16:25.813454+00:00
-- url     : https://prove2.me/theorems/9c004f71-5183-5a72-bbac-788ae881dc65
-- title:
--   Plane Split: eq span fixed
-- statement:
--   The Plane Split construction uses the eq span fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L118-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L118-L171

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

theorem GlobalTheory.PlaneSplit.eq_span_fixed (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t)) (𝔫 : Ideal (𝓞 E))
    (h𝔫 : Submodule.span (𝓞 E) {t | ∃ x ∈ N, ∃ y ∈ N, t = star x * β * y} =
      Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫) :
    𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} := by sorry
