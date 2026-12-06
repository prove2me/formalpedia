-- Prove2me | Theorems.hex_76.hex_d1.Thm_GlobalTheory_CompanionTheory_DenseKFin_exists_entry_nhds
-- name    : GlobalTheory.CompanionTheory.DenseKFin.exists_entry_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:20:46.07648+00:00
-- url     : https://prove2.me/theorems/76d15b3c-90b3-5a92-ab8f-77fb78084d9c
-- title:
--   Dense KFin: exists entry nhds
-- statement:
--   The Dense KFin construction uses the exists entry nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean#L114-L127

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
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.CompanionTheory.DenseKFin.exists_entry_nhds {n : ℕ} {N : Set (Matrix (Fin n) (Fin n) A)} (hN : N ∈ 𝓝 (0 : Matrix (Fin n) (Fin n) A)) :
    ∃ V ∈ 𝓝 (0 : A), ∀ m : Matrix (Fin n) (Fin n) A, (∀ i j, m i j ∈ V) → m ∈ N := by sorry
