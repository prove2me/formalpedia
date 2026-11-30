-- Prove2me | Theorems.hex_90.hex_cf.Thm_BookProof_FockStatistics_essentiallySelfAdjointOn_fermionic_core_of_esa_inc
-- name    : BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-10T03:25:14.131199+00:00
-- url     : https://prove2.me/theorems/90cfdee2-22c8-4ade-84f2-776bf829e5af
-- title:
--   `BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc` (hcore : IsGraphCore D₀ A) (n : ℕ) : EssentiallySelfAdjointOn (redDom (fermionicProj Hs n) (sectorCore Hs
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockStatisticsEsa`.
--
--   `BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc` (hcore : IsGraphCore D₀ A) (n : ℕ) : EssentiallySelfAdjointOn (redDom (fermionicProj Hs n) (sectorCore Hs D D₀ n)) (fermionicCoreOp Hs D A D₀ n)
--
--   Formalization note: Lean 4 identifier `BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc`.
--
--   Replaces the unprovable node `BookProof_FockStatistics_essentiallySelfAdjointOn_fermionic_core_of_esa`, whose stored preamble declared `Hs`, `D`, `A` (and `D₀`) a second time: Lean treats a re-declaration as a new variable, so the hypotheses constrain one `(D, A)` while the conclusion is about an unrelated one. The `_inc` suffix publishes the same statement with a single, correct variable block -- nothing else changes.

-- Generated from ChapterFockStatisticsEsa.lean — theorem BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_c4.hex_0f.Def_ChapterEsaOneParticleDGamma
import Mathlib
import Definitions.hex_d9.hex_28.Def_ChapterFockStatisticsEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_78.hex_31.Def_ChapterFockStatisticsCompletion
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore



open scoped TensorProduct ENNReal
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm BookProof.PermSector
open BookProof.SecondQuantizationCore BookProof.DirectSumEsa

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {Hs : IPSpace} [CompleteSpace Hs.carrier] {D : Submodule ℂ Hs.carrier}
  (A : D →ₗ[ℂ] Hs.carrier) (hdense : Dense (D : Set Hs.carrier)) (hsym : SymmetricOn D A)
  (hesa : EssentiallySelfAdjointOn D A)
variable {D₀ : Submodule ℂ Hs.carrier}

include hdense hesa hsym in

theorem BookProof.FockStatistics.essentiallySelfAdjointOn_fermionic_core_of_esa_inc (hcore : IsGraphCore D₀ A) (n : ℕ) :
    EssentiallySelfAdjointOn (redDom (fermionicProj Hs n) (sectorCore Hs D D₀ n))
      (fermionicCoreOp Hs D A D₀ n) := by sorry
