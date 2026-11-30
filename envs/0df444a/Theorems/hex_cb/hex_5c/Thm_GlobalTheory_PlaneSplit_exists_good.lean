-- Prove2me | Theorems.hex_cb.hex_5c.Thm_GlobalTheory_PlaneSplit_exists_good
-- name    : GlobalTheory.PlaneSplit.exists_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:35.713292+00:00
-- url     : https://prove2.me/theorems/cb5c0ade-4321-59da-947e-54a3159300a2
-- title:
--   Plane Split: exists good
-- statement:
--   The Plane Split construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L78-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L78-L116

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

theorem GlobalTheory.PlaneSplit.exists_good (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t))
    (𝔭 : Ideal (𝓞 E)) (h𝔭 : 𝔭 ≠ ⊤) :
    ∃ x ∈ N, ∃ a ∈ P, ∃ b ∈ P, star x * β * a ∉ Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔭 ∧
      star b * β * x ∉ Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔭 := by sorry
