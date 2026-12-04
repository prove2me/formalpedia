-- Prove2me | Theorems.hex_db.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:51.908947+00:00
-- url     : https://prove2.me/theorems/db5d1026-d2a1-53c1-b1a4-3ba479fc5429
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis basis Hom app free Sec 3f5d71f61750: P2 M Ground Theory Heights  Heights Model Pullback Basis basis Hom app free Sec 3f5d71f61750
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis basis Hom app free Sec 3f5d71f61750 construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis basis Hom app free Sec 3f5d71f61750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L91-L98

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

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750 (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) {n : ℕ}
    (t : Fin n → Γ(N, W)) (V : X.Opens) (r : Fin n → Γ(X, V)) :
    (basisHom N hW t).app V (freeSec V r) =
      ∑ i, r i • (N.presheaf.map (homOfLE (le_top.trans hW : V ≤ W)).op).hom (t i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«basisHom_app_freeSec» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750
