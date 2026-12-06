-- Prove2me | Theorems.hex_83.hex_e9.Thm_GlobalTheory_CompanionTheory_DenseKFin_exists_fixed_near
-- name    : GlobalTheory.CompanionTheory.DenseKFin.exists_fixed_near
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:19:15.426248+00:00
-- url     : https://prove2.me/theorems/83e9e129-ef0e-5bd6-be15-1e040cd0f438
-- title:
--   Dense KFin: exists fixed near
-- statement:
--   The Dense KFin construction uses the exists fixed near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L28-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L28-L77

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DenseKFin
variable {X Γ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [Group Γ]

theorem GlobalTheory.CompanionTheory.DenseKFin.exists_fixed_near (π : Γ →* (X →L[ℂ] X)) (hiso : ∀ g x, ‖π g x‖ = ‖x‖)
    (C : Submodule ℂ X) (hC : IsClosed (C : Set X)) (hinv : ∀ g, ∀ x ∈ C, π g x ∈ C)
    {v : X} (hv : v ∈ C) {ε : ℝ} (hε : ∀ g, ‖π g v - v‖ ≤ ε) :
    ∃ w ∈ C, (∀ g, π g w = w) ∧ ‖w - v‖ ≤ ε := by sorry
