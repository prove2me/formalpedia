-- Prove2me | Theorems.hex_6e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Inter_OrbitCompNonvanish_isMultiHomog_component_c257cf16c06e
-- name    : P2M_GroundTheory_Heights__Heights_Inter_OrbitCompNonvanish_isMultiHomog_component_c257cf16c06e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:41:15.745468+00:00
-- url     : https://prove2.me/theorems/6e75da58-841b-4ed9-9b08-bc9069c45509
-- title:
--   P2 M Ground Theory Heights  Heights Inter Orbit Comp Nonvanish is Multi Homog component c257cf16c06e: P2 M Ground Theory Heights  Heights Inter Orbit Comp Nonvanish is Multi Homog component c257cf16c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Orbit Comp Nonvanish is Multi Homog component c257cf16c06e construction uses the P2 M Ground Theory Heights  Heights Inter Orbit Comp Nonvanish is Multi Homog component c257cf16c06e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/POrbitCompNonvanish.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/POrbitCompNonvanish.lean#L29-L34

import Mathlib
import Definitions.hex_12.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodF
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_76.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsOrbitCompNonvanish
import Definitions.hex_0b.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_POrbitCompNonvanish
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
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_OrbitCompNonvanish_isMultiHomog_component_c257cf16c06e (E : MRing ι) (δ : K →₀ ℕ) :
    IsMultiHomog (weightedHomogeneousComponent (blkWt (ι := ι)) δ E) δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«OrbitCompNonvanish».«isMultiHomog_component» := P2M_GroundTheory_Heights__Heights_Inter_OrbitCompNonvanish_isMultiHomog_component_c257cf16c06e
