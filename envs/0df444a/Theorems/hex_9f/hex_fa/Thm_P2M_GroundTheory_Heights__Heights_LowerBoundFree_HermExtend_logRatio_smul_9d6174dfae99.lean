-- Prove2me | Theorems.hex_9f.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:25.50722+00:00
-- url     : https://prove2.me/theorems/9ffa98e0-9396-57ee-98ac-6c2a018f6423
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend log Ratio smul 9d6174dfae99: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend log Ratio smul 9d6174dfae99
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend log Ratio smul 9d6174dfae99 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend log Ratio smul 9d6174dfae99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L189-L195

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
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) :
    logRatio a F (torusSmul c z) = logRatio a F z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«logRatio_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_logRatio_smul_9d6174dfae99
