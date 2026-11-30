-- Prove2me | Theorems.hex_cd.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_494d6cc3f566
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_494d6cc3f566
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:38.756923+00:00
-- url     : https://prove2.me/theorems/cdb51e85-1d44-59d9-8a06-e17f664b7f42
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm 494d6cc3f566: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm 494d6cc3f566
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm 494d6cc3f566 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm 494d6cc3f566 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L25-L29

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_494d6cc3f566 (a : K → ℤ) {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log (refNorm a z) = ∑ k, (a k : ℝ) / 2 * Real.log (∑ i, ‖z ⟨k, i⟩‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«log_refNorm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_494d6cc3f566
