-- Prove2me | Theorems.hex_7d.hex_83.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_cxHessian_congr_9001d88190e3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_cxHessian_congr_9001d88190e3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:26.728316+00:00
-- url     : https://prove2.me/theorems/7d832308-399a-4a27-97bb-3ee68f1b85fc
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil cx Hessian congr 9001d88190e3: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil cx Hessian congr 9001d88190e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil cx Hessian congr 9001d88190e3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil cx Hessian congr 9001d88190e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L18-L22

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Theorems.hex_a5.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_cxHessian_congr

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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_cxHessian_congr_9001d88190e3 {D : ℕ} {f f' : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (h : f =ᶠ[𝓝 y] f') :
    cxHessian f y = cxHessian f' y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«cxHessian_congr» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_cxHessian_congr_9001d88190e3
