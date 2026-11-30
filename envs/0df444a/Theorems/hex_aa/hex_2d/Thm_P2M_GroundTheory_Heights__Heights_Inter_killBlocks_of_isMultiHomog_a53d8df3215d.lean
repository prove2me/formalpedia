-- Prove2me | Theorems.hex_aa.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Inter_killBlocks_of_isMultiHomog_a53d8df3215d
-- name    : P2M_GroundTheory_Heights__Heights_Inter_killBlocks_of_isMultiHomog_a53d8df3215d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:27:18.769456+00:00
-- url     : https://prove2.me/theorems/aa2d8ce3-d054-4d21-8863-10146f4a23d0
-- title:
--   P2 M Ground Theory Heights  Heights Inter kill Blocks of is Multi Homog a53d8df3215d: P2 M Ground Theory Heights  Heights Inter kill Blocks of is Multi Homog a53d8df3215d
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter kill Blocks of is Multi Homog a53d8df3215d construction uses the P2 M Ground Theory Heights  Heights Inter kill Blocks of is Multi Homog a53d8df3215d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ArithVarZero.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ArithVarZero.lean#L43-L66

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_f5.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_UniquenessDegreeFormOfIntersectionForm
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_killBlocks_of_isMultiHomog_a53d8df3215d (S : Set K) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    killBlocks S f = f ∨ killBlocks S f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«killBlocks_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_Inter_killBlocks_of_isMultiHomog_a53d8df3215d
