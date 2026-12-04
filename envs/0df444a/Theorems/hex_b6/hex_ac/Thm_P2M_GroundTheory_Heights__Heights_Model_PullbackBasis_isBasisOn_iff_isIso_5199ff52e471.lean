-- Prove2me | Theorems.hex_b6.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_iff_isIso_5199ff52e471
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_iff_isIso_5199ff52e471
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:49.28428+00:00
-- url     : https://prove2.me/theorems/b6aca1e9-712d-55ea-9f71-1790d1c265d2
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis is Basis On iff is Iso 5199ff52e471: P2 M Ground Theory Heights  Heights Model Pullback Basis is Basis On iff is Iso 5199ff52e471
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis is Basis On iff is Iso 5199ff52e471 construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis is Basis On iff is Iso 5199ff52e471 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L100-L118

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

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_iff_isIso_5199ff52e471 (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) {n : ℕ}
    (t : Fin n → Γ(N, W)) : IsBasisOn N W t ↔ IsIso (basisHom N hW t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«isBasisOn_iff_isIso» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_iff_isIso_5199ff52e471
