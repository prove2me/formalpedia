-- Prove2me | Theorems.hex_6e.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_prod_le_pow_f45b37ef4ea8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_prod_le_pow_f45b37ef4ea8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:00:16.015714+00:00
-- url     : https://prove2.me/theorems/6e9e8dc7-d658-529b-a78c-cb2f8f4ae132
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm prod le pow f45b37ef4ea8: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm prod le pow f45b37ef4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm prod le pow f45b37ef4ea8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm prod le pow f45b37ef4ea8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L29-L36

import Mathlib
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_84.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormRoots
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_95.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormPullback

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_prod_le_pow_f45b37ef4ea8 {B : ℝ} (hB : 0 ≤ B) (m : Multiset ℂ) (h : ∀ x ∈ m, ‖x‖ ≤ B) :
    ‖m.prod‖ ≤ B ^ Multiset.card m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPullback».«norm_prod_le_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_prod_le_pow_f45b37ef4ea8
