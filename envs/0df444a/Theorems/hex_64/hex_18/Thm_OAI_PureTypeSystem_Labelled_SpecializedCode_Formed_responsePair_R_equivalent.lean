-- Prove2me | Theorems.hex_64.hex_18.Thm_OAI_PureTypeSystem_Labelled_SpecializedCode_Formed_responsePair_R_equivalent
-- name    : OAI.PureTypeSystem.Labelled.SpecializedCode.Formed.responsePair_R_equivalent
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T03:04:19.621566+00:00
-- url     : https://prove2.me/theorems/641829eb-aadc-4a8e-8633-4bd5cb4e1b5d
-- title:
--   OAI.PureTypeSystem.Labelled.SpecializedCode.Formed.responsePair_R_equivalent: intermediate lemma from OpenAI, Weak and strong normalization in pure type systems
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.PureTypeSystem.weak_implies_strong`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Weak and strong normalization in pure type systems*, OpenAI Math Release, September 25, 2026, result family 245, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.PureTypeSystem.Labelled.SpecializedCode.Formed.responsePair_R_equivalent` of [lean/OAI/Computability/TypeSystem/Diagonal.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/TypeSystem/Diagonal.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.PureTypeSystem.Labelled.SpecializedCode.Formed`):
--
--   ```lean
--   theorem responsePair_R_equivalent {v x : Expr S}
--       (hv : HasType P Γ v B.relational.probe.carrier) (mv : WellModed γ v .data)
--       (hx : HasType P Γ x B.xType) (mx : WellModed γ x .data)
--       (hr : Proves P Γ γ (B.response L.code KY.code KP.code v))
--       (hu : Proves P Γ γ (B.relational.valid L.code KY.code KP.code x)) :
--       Equivalent P Γ γ (B.propertyR L.code KY.code KP.code
--         (B.pair L.code KY.code KP.code (B.part L.code KY.code KP.code v) (B.observation.tagged L.code 0 x)))
--         (B.relational.le L.code KY.code KP.code (B.responsePred L.code KY.code KP.code v) x)
--   ```
--
--   **Definitions.** The statement is written with `OAI.PureTypeSystem.Labelled.Equivalent`, `OAI.PureTypeSystem.Labelled.Expr`, `OAI.PureTypeSystem.Labelled.HasType`, `OAI.PureTypeSystem.Labelled.LogicSetup`, `OAI.PureTypeSystem.Labelled.Mode`, `OAI.PureTypeSystem.Labelled.Proves`, `OAI.PureTypeSystem.Labelled.QuantifierRoute`, `OAI.PureTypeSystem.Labelled.SpecializedCode`, `OAI.PureTypeSystem.Labelled.WellModed`, `OAI.PureTypeSystem.Labelled.LogicSetup.code`, `OAI.PureTypeSystem.Labelled.ObservationCode.tagged`, `OAI.PureTypeSystem.Labelled.ProbeCode.carrier`, `OAI.PureTypeSystem.Labelled.QuantifierRoute.code`, `OAI.PureTypeSystem.Labelled.RelationalCode.le`, `OAI.PureTypeSystem.Labelled.RelationalCode`, `OAI.PureTypeSystem.Labelled.RelationalCode.valid`, `OAI.PureTypeSystem.Labelled.SpecializedCode.Formed`, `OAI.PureTypeSystem.Labelled.SpecializedCode.pair`, `OAI.PureTypeSystem.Labelled.SpecializedCode.part`, `OAI.PureTypeSystem.Labelled.SpecializedCode.propertyR`, `OAI.PureTypeSystem.Labelled.SpecializedCode.relational`, `OAI.PureTypeSystem.Labelled.SpecializedCode.response`, `OAI.PureTypeSystem.Labelled.SpecializedCode.responsePred` and `OAI.PureTypeSystem.Labelled.SpecializedCode.xType` (definitions bundle `OAIQ5T6000` of this split); `OAI.PureTypeSystem.Specification` (the published bundle `Def_TypeSystemNormalization`).
--
--   **Used by.** The proof of `OAI.PureTypeSystem.Labelled.SpecializedCode.Formed.shift_predecessor` of this split imports it.
-- source:
--   OpenAI, Weak and strong normalization in pure type systems, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 245; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/TypeSystem/Diagonal.lean (declaration OAI.PureTypeSystem.Labelled.SpecializedCode.Formed.responsePair_R_equivalent)

import Mathlib
import Definitions.hex_4b.hex_96.Def_TypeSystemNormalization
import Definitions.hex_13.hex_fa.Def_OAIQ5T6000

section

attribute [-instance] _root_.OAI.PureTypeSystem.Candidates.instCompleteLatticeCandidate _root_.OAI.PureTypeSystem.Candidates.instCompleteLatticeSignedCandidate _root_.OAI.PureTypeSystem.Candidates.instInfSetCandidate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace PureTypeSystem.Labelled
universe u
variable {S : Type u} {P : Specification S}

namespace SpecializedCode.Formed

section
variable {Γ : List (Expr S)} {γ : Nat → Mode} {C : Set (Set S)}
    {L : LogicSetup P Γ γ C} {I J k p n g j h : Set S} {B : SpecializedCode S}
    (H : B.Formed L I J k p n g j h) (KY : QuantifierRoute L.witnesses C L.base j)
    (KP : QuantifierRoute L.witnesses C L.base h)
include H

theorem responsePair_R_equivalent {v x : Expr S}
    (hv : HasType P Γ v B.relational.probe.carrier) (mv : WellModed γ v .data)
    (hx : HasType P Γ x B.xType) (mx : WellModed γ x .data)
    (hr : Proves P Γ γ (B.response L.code KY.code KP.code v))
    (hu : Proves P Γ γ (B.relational.valid L.code KY.code KP.code x)) :
    Equivalent P Γ γ (B.propertyR L.code KY.code KP.code
      (B.pair L.code KY.code KP.code (B.part L.code KY.code KP.code v) (B.observation.tagged L.code 0 x)))
      (B.relational.le L.code KY.code KP.code (B.responsePred L.code KY.code KP.code v) x) := by
  sorry

end

end SpecializedCode.Formed

end PureTypeSystem.Labelled

end OAI
end
