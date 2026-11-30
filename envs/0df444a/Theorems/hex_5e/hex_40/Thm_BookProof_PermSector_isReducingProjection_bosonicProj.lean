-- Prove2me | Theorems.hex_5e.hex_40.Thm_BookProof_PermSector_isReducingProjection_bosonicProj
-- name    : BookProof.PermSector.isReducingProjection_bosonicProj
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:44:35.181759+00:00
-- url     : https://prove2.me/theorems/5e40f620-2037-4669-aa55-84bb5ebf1fd9
-- title:
--   `BookProof.PermSector.isReducingProjection_bosonicProj` (n : ℕ) : IsReducingProjection (bosonicProj Hs n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.isReducingProjection_bosonicProj` (n : ℕ) : IsReducingProjection (bosonicProj Hs n)
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.isReducingProjection_bosonicProj`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.isReducingProjection_bosonicProj
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.isReducingProjection_bosonicProj (n : ℕ) : IsReducingProjection (bosonicProj Hs n) := by sorry
