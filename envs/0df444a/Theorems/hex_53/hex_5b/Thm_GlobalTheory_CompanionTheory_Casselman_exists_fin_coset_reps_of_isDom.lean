-- Prove2me | Theorems.hex_53.hex_5b.Thm_GlobalTheory_CompanionTheory_Casselman_exists_fin_coset_reps_of_isDom
-- name    : GlobalTheory.CompanionTheory.Casselman.exists_fin_coset_reps_of_isDom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:29.285042+00:00
-- url     : https://prove2.me/theorems/535b775b-1551-5ac5-8192-a2014480808e
-- title:
--   Casselman: exists fin coset reps of is Dom
-- statement:
--   The Casselman construction uses the exists fin coset reps of is Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantCosetRepsUnipotent.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantCosetRepsUnipotent.lean#L11-L19

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_45.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemInfConjOfIsDom
import Definitions.hex_67.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterConjIsOpen
import Definitions.hex_2d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetReps
import Definitions.hex_a4.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetRepsUnipotent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casselman

theorem GlobalTheory.CompanionTheory.Casselman.exists_fin_coset_reps_of_isDom : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : PositivityTheory.SphericalProduct.CassData G), ∀ t : D.T, D.IsDom t → ∃ r : ℕ, 0 < r ∧ ∃ x : Fin r → G,
      (∀ i, x i ∈ D.J ⊓ D.N) ∧
        ∀ y ∈ D.J, ∃! i, (x i)⁻¹ * y ∈ D.J ⊓ D.J.map (MulAut.conj (t : G)).toMonoidHom := by sorry
