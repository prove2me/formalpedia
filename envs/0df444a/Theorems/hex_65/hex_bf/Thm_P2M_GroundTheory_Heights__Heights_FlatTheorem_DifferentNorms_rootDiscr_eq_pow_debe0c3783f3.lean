-- Prove2me | Theorems.hex_65.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:48.072816+00:00
-- url     : https://prove2.me/theorems/65bf2a03-0b66-59ab-937e-8b76569694e8
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Different Norms root Discr eq pow debe0c3783f3: P2 M Ground Theory Heights  Heights Flat Theorem Different Norms root Discr eq pow debe0c3783f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Different Norms root Discr eq pow debe0c3783f3 construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Different Norms root Discr eq pow debe0c3783f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDifferentNormsX.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDifferentNormsX.lean#L10-L22

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX
import Definitions.hex_2d.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDifferentNormsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open NumberField

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3 (K E : Type) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] :
    rootDiscr K = (((discr K).natAbs : ℝ) ^ Module.finrank K E) ^
      ((Module.finrank ℚ E : ℝ)⁻¹) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«DifferentNorms».«rootDiscr_eq_pow» := P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3
