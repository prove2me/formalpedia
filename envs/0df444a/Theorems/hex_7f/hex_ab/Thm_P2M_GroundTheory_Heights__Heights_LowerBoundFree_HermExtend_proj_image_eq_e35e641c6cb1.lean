-- Prove2me | Theorems.hex_7f.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:10.01571+00:00
-- url     : https://prove2.me/theorems/7fab1d92-0afb-5f3d-a68a-4ed27235d384
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend proj image eq e35e641c6cb1: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend proj image eq e35e641c6cb1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend proj image eq e35e641c6cb1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend proj image eq e35e641c6cb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L162-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L162-L176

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1 {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) :
    proj '' mcPts P = proj '' unitPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«proj_image_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1
