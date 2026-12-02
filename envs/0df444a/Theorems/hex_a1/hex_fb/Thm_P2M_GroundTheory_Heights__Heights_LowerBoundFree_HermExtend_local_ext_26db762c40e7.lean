-- Prove2me | Theorems.hex_a1.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:21.967138+00:00
-- url     : https://prove2.me/theorems/a1fbea4c-39b5-5356-8629-865835fb8fa2
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend local ext 26db762c40e7: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend local ext 26db762c40e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend local ext 26db762c40e7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend local ext 26db762c40e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L212-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L212-L246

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7 (hP : IsMultiHomogIdeal P) (hpos : ∀ z ∈ mcPts P, 0 < F z)
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    (hS : SmoothAlong (mcPts P) F) {z₀ : (Σ k, ι k) → ℂ} (hz₀ : z₀ ∈ mcPts P) :
    ∃ W ∈ 𝓝 (proj z₀), ∃ g : ((Σ k, ι k × ι k) → ℂ) → ℝ, ContDiffOn ℝ 𝕟 g W ∧
      ∀ Q ∈ W ∩ proj '' mcPts P, g Q = descend P a F Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«local_ext» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_local_ext_26db762c40e7
