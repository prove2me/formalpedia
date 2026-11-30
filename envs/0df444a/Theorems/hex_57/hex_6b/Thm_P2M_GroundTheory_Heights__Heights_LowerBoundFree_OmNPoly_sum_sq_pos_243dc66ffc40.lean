-- Prove2me | Theorems.hex_57.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_sum_sq_pos_243dc66ffc40
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_sum_sq_pos_243dc66ffc40
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:27.664207+00:00
-- url     : https://prove2.me/theorems/576bb598-9c5e-5aba-a5a8-6ccde3a16b12
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly sum sq pos 243dc66ffc40: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly sum sq pos 243dc66ffc40
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly sum sq pos 243dc66ffc40 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly sum sq pos 243dc66ffc40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L19-L23

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_sum_sq_pos_243dc66ffc40 {z : (Σ k, ι k) → ℂ} {k : K} (hz : ∃ i, z ⟨k, i⟩ ≠ 0) :
    0 < ∑ i, ‖z ⟨k, i⟩‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«sum_sq_pos» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_sum_sq_pos_243dc66ffc40
