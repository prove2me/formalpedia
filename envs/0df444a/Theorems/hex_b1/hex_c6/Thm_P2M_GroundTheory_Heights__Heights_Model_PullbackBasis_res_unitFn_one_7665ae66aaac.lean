-- Prove2me | Theorems.hex_b1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_res_unitFn_one_7665ae66aaac
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_res_unitFn_one_7665ae66aaac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:01.16043+00:00
-- url     : https://prove2.me/theorems/b1c67a1f-5ccc-5a46-a077-dbfe1f464c4e
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis res unit Fn one 7665ae66aaac: P2 M Ground Theory Heights  Heights Model Pullback Basis res unit Fn one 7665ae66aaac
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis res unit Fn one 7665ae66aaac construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis res unit Fn one 7665ae66aaac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L24-L26

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_res_unitFn_one_7665ae66aaac {V W : X.Opens} (h : V ≤ W) :
    ((structureModule X).presheaf.map (homOfLE h).op).hom (unitFn W 1) = unitFn V 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«res_unitFn_one» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_res_unitFn_one_7665ae66aaac
