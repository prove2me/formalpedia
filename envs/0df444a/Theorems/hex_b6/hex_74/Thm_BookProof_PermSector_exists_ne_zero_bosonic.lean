-- Prove2me | Theorems.hex_b6.hex_74.Thm_BookProof_PermSector_exists_ne_zero_bosonic
-- name    : BookProof.PermSector.exists_ne_zero_bosonic
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:08:25.90377+00:00
-- url     : https://prove2.me/theorems/b6746d07-4b18-403a-b29f-d6eae215e631
-- title:
--   `BookProof.PermSector.exists_ne_zero_bosonic` (n : ℕ) (hD : D ≤ D₂) {a : Hs.carrier} (haD : a ∈ D) (ha0 : a ≠ 0) : ∃ x : redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n), x ≠ 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.exists_ne_zero_bosonic` (n : ℕ) (hD : D ≤ D₂) {a : Hs.carrier} (haD : a ∈ D) (ha0 : a ≠ 0) : ∃ x : redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n), x ≠ 0
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.exists_ne_zero_bosonic`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.exists_ne_zero_bosonic
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.DirectSumEsa
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.exists_ne_zero_bosonic (n : ℕ) (hD : D ≤ D₂) {a : Hs.carrier} (haD : a ∈ D)
    (ha0 : a ≠ 0) : ∃ x : redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n), x ≠ 0 := by sorry
