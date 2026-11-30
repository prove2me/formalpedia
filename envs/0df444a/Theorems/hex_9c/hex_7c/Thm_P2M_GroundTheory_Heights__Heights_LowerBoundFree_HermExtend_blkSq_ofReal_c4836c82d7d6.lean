-- Prove2me | Theorems.hex_9c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_ofReal_c4836c82d7d6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_ofReal_c4836c82d7d6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:27:58.588006+00:00
-- url     : https://prove2.me/theorems/9c7cb221-379d-5212-ad9a-365ed1d0aff1
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend blk Sq of Real c4836c82d7d6: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend blk Sq of Real c4836c82d7d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend blk Sq of Real c4836c82d7d6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend blk Sq of Real c4836c82d7d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L45-L50

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_ofReal_c4836c82d7d6 (z : (Σ k, ι k) → ℂ) (k : K) :
    ((blkSq z k : ℝ) : ℂ) = ∑ j, starRingEnd ℂ (z ⟨k, j⟩) * z ⟨k, j⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«blkSq_ofReal» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_ofReal_c4836c82d7d6
