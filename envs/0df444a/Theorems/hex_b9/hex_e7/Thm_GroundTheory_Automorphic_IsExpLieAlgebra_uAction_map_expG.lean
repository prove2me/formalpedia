-- Prove2me | Theorems.hex_b9.hex_e7.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_uAction_map_expG
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.uAction_map_expG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:16.089853+00:00
-- url     : https://prove2.me/theorems/b9e7ba13-7456-529f-b4b1-c54d0a6590ae
-- title:
--   Is Exp Lie Algebra: u Action map exp G
-- statement:
--   The Is Exp Lie Algebra construction uses the u Action map exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L119-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L119-L167

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
variable [CompleteSpace E]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.uAction_map_expG (hπ : ∀ g, ‖π g‖ ≤ 1) {z : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra}
    (hz : z ∈ h.centerU) {v : E} (hv : h.IsSmoothVector π v) (X : 𝔤) :
    (h.uAction π z ⟨π (h.expG X) v, h.isSmoothVector_map π hv _⟩ : E) =
      π (h.expG X) (h.uAction π z ⟨v, hv⟩) := by sorry
