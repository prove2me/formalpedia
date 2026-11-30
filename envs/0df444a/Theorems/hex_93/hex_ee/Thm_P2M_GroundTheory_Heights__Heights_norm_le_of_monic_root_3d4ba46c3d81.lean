-- Prove2me | Theorems.hex_93.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81
-- name    : P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:52:41.873904+00:00
-- url     : https://prove2.me/theorems/93ee8558-f4e7-427a-a738-04283e03f402
-- title:
--   P2 M Ground Theory Heights  Heights norm le of monic root 3d4ba46c3d81: P2 M Ground Theory Heights  Heights norm le of monic root 3d4ba46c3d81
-- statement:
--   The P2 M Ground Theory Heights  Heights norm le of monic root 3d4ba46c3d81 construction uses the P2 M Ground Theory Heights  Heights norm le of monic root 3d4ba46c3d81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L10-L46

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81 {A : Type*} [CommRing A] (p : Polynomial A) (hp : p.Monic)
    (f : A →+* ℂ) (z : ℂ) (hz : p.eval₂ f z = 0) (M : ℕ → ℝ)
    (hM : ∀ j < p.natDegree, ‖f (p.coeff j)‖ ≤ M j) :
    ‖z‖ ≤ max 1 (∑ j ∈ Finset.range p.natDegree, M j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«norm_le_of_monic_root» := P2M_GroundTheory_Heights__Heights_norm_le_of_monic_root_3d4ba46c3d81
