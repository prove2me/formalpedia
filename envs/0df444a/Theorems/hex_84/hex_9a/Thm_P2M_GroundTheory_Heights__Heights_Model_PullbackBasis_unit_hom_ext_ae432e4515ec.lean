-- Prove2me | Theorems.hex_84.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:51.782542+00:00
-- url     : https://prove2.me/theorems/849a3ff6-35d2-5187-b759-c7aa90240ee7
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis unit hom ext ae432e4515ec: P2 M Ground Theory Heights  Heights Model Pullback Basis unit hom ext ae432e4515ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis unit hom ext ae432e4515ec construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis unit hom ext ae432e4515ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L61-L63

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

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec {N : X.Modules} {φ ψ : structureModule X ⟶ N} {W : X.Opens} (hW : ⊤ ≤ W)
    (h : φ.app W (unitFn W 1) = ψ.app W (unitFn W 1)) : φ = ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«unit_hom_ext» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec
