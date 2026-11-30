-- Prove2me | Theorems.hex_6f.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hermOfFun_h_of_mem_7e8e536b4be4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hermOfFun_h_of_mem_7e8e536b4be4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:06.793135+00:00
-- url     : https://prove2.me/theorems/6f07fea1-9cd5-5d7f-b24e-4381bd40090d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth herm Of Fun h of mem 7e8e536b4be4: P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth herm Of Fun h of mem 7e8e536b4be4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth herm Of Fun h of mem 7e8e536b4be4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth herm Of Fun h of mem 7e8e536b4be4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarSmooth.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarSmooth.lean#L23-L44

import Mathlib
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.NbarSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hermOfFun_h_of_mem_7e8e536b4be4 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {a : K → ℤ}
    {F : ((Σ k, ι k) → ℂ) → ℝ}
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) (hpos : 0 < F z) : (hermOfFun ι a F).h z = F z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«NbarSmooth».«hermOfFun_h_of_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_hermOfFun_h_of_mem_7e8e536b4be4
