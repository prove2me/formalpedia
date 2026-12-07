-- Prove2me | Theorems.hex_c0.hex_46.Thm_GlobalTheory_CompanionTheory_DenseKFin_le_closure_span
-- name    : GlobalTheory.CompanionTheory.DenseKFin.le_closure_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:19:52.07374+00:00
-- url     : https://prove2.me/theorems/c0461d64-c90a-591b-ade4-bd0cebe4b902
-- title:
--   Dense KFin: le closure span
-- statement:
--   The Dense KFin construction uses the le closure span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L195-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L195-L265

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf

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
variable {G X A K : Type} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]

theorem GlobalTheory.CompanionTheory.DenseKFin.le_closure_span (π : G →* (X →L[ℂ] X)) (hiso : ∀ g x, ‖π g x‖ = ‖x‖) (fin : A →* G) (inf : K →* G)
    (hfin : ∀ x, Continuous fun u => π (fin u) x) (hinf : ∀ x, Continuous fun k => π (inf k) x)
    (hcomm : ∀ u k, fin u * inf k = inf k * fin u)
    (hopen : ∀ W ∈ 𝓝 (1 : A), ∃ U : Subgroup A, IsOpen (U : Set A) ∧ (U : Set A) ⊆ W)
    (H : Submodule ℂ X) (hH : IsSubrep π H) :
    H ≤ (Submodule.span ℂ {F | F ∈ H ∧ IsOpen {u | π (fin u) F = F} ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => π (inf k) F))}).topologicalClosure := by sorry
