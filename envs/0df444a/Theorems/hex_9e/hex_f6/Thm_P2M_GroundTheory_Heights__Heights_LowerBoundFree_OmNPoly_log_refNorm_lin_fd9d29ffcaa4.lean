-- Prove2me | Theorems.hex_9e.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_lin_fd9d29ffcaa4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_lin_fd9d29ffcaa4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:20.267912+00:00
-- url     : https://prove2.me/theorems/9ef6040a-f323-5334-8321-b4e14621d456
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm lin fd9d29ffcaa4: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm lin fd9d29ffcaa4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm lin fd9d29ffcaa4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly log ref Norm lin fd9d29ffcaa4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L31-L39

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_lin_fd9d29ffcaa4 (m a : K → ℤ) (q p : ℕ) {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log (refNorm ((q : ℤ) • m + (p : ℤ) • a) z) =
      q * Real.log (refNorm m z) + p * Real.log (refNorm a z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«log_refNorm_lin» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_lin_fd9d29ffcaa4
