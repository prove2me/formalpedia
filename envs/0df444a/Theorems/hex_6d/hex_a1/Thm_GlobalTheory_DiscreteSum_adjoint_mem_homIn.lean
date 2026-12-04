-- Prove2me | Theorems.hex_6d.hex_a1.Thm_GlobalTheory_DiscreteSum_adjoint_mem_homIn
-- name    : GlobalTheory.DiscreteSum.adjoint_mem_homIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:51.615491+00:00
-- url     : https://prove2.me/theorems/6da11371-4f68-5ad3-9075-d79a823ebcca
-- title:
--   Discrete Sum: adjoint mem hom In
-- statement:
--   The Discrete Sum construction uses the adjoint mem hom In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L68-L72

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}

theorem GlobalTheory.DiscreteSum.adjoint_mem_homIn [CompleteSpace H] (hπ : IsUnitaryRep π) (hρ : IsUnitaryRep ρ) {T : H →L[ℂ] K}
    (hT : T ∈ homIn π ρ ⊤) : adjoint T ∈ homIn ρ π ⊤ := by sorry
