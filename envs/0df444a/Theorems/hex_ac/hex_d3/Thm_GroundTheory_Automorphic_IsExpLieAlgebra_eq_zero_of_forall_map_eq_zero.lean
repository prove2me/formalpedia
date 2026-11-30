-- Prove2me | Theorems.hex_ac.hex_d3.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_eq_zero_of_forall_map_eq_zero
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_forall_map_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:48.812742+00:00
-- url     : https://prove2.me/theorems/acd3dfba-4a5f-5746-b20b-df09bed77130
-- title:
--   Is Exp Lie Algebra: eq zero of forall map eq zero
-- statement:
--   The Is Exp Lie Algebra construction uses the eq zero of forall map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L306-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L306-L499

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace Manifold
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_forall_map_eq_zero (hπ : ∀ g, ‖π g‖ ≤ 1)
    {l : h.smoothVectors π →ₗ[ℂ] ℂ} (hl : h.IsSmoothContinuous π l) {v : E}
    (hv : h.IsSmoothVector π v)
    (hdense : (Submodule.span ℂ (range fun g => π g v)).topologicalClosure = ⊤)
    (hvan : ∀ g, l (h.smoothMap π hv g) = 0) : l = 0 := by sorry
