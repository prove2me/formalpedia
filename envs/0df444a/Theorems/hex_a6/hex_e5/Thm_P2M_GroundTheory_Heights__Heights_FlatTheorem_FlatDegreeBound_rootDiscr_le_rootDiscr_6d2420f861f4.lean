-- Prove2me | Theorems.hex_a6.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:11:37.736529+00:00
-- url     : https://prove2.me/theorems/a6e50d8d-8fb6-4193-9f0c-57b583e31a02
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound root Discr le root Discr 6d2420f861f4: P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound root Discr le root Discr 6d
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound root Discr le root Discr 6d2420f861f4 construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Flat Degree Bound root Discr le root Discr 6d2420f861f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlatDegreeBoundX.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlatDegreeBoundX.lean#L16-L46

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX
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

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4 (K E : Type) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] : rootDiscr K ≤ rootDiscr E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«FlatDegreeBound».«rootDiscr_le_rootDiscr» := P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4
