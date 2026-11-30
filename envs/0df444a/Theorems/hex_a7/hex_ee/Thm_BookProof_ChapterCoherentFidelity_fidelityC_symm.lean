-- Prove2me | Theorems.hex_a7.hex_ee.Thm_BookProof_ChapterCoherentFidelity_fidelityC_symm
-- name    : BookProof.ChapterCoherentFidelity.fidelityC_symm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:50:02.638352+00:00
-- url     : https://prove2.me/theorems/a7eea122-d30b-40c2-8d24-072378f4e88c
-- title:
--   `BookProof.ChapterCoherentFidelity.fidelityC_symm` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = fidelityC k q
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentFidelity`.
--
--   `BookProof.ChapterCoherentFidelity.fidelityC_symm` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = fidelityC k q
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentFidelity.fidelityC_symm`.

-- Generated from ChapterCoherentFidelity.lean — theorem BookProof.ChapterCoherentFidelity.fidelityC_symm
import Definitions.hex_65.hex_ea.Def_ChapterCoherentOverlapComplex
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
open BookProof.ChapterCoherentFidelity


open scoped BigOperators

noncomputable section


open BookProof.ChapterCoherentOverlapComplex BookProof.ChapterSoftmaxSharpness

variable {n m : ℕ}

theorem BookProof.ChapterCoherentFidelity.fidelityC_symm (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = fidelityC k q := by sorry
