-- Prove2me | Theorems.hex_d3.hex_6a.Thm_BookProof_ChapterCoherentFidelity_fidelityC_eq_one_iff
-- name    : BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:51:20.163248+00:00
-- url     : https://prove2.me/theorems/d36a8e73-f5dd-42a9-af23-312db6868916
-- title:
--   `BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = 1 ↔ q = k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentFidelity`.
--
--   `BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff` (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = 1 ↔ q = k
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff`.

-- Generated from ChapterCoherentFidelity.lean — theorem BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff
import Definitions.hex_65.hex_ea.Def_ChapterCoherentOverlapComplex
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
open BookProof.ChapterCoherentFidelity


open scoped BigOperators

noncomputable section


open BookProof.ChapterCoherentOverlapComplex BookProof.ChapterSoftmaxSharpness

variable {n m : ℕ}

theorem BookProof.ChapterCoherentFidelity.fidelityC_eq_one_iff (q k : EuclideanSpace ℂ (Fin n)) :
    fidelityC q k = 1 ↔ q = k := by sorry
