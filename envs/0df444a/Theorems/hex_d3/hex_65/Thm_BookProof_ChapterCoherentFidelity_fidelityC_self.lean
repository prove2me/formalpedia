-- Prove2me | Theorems.hex_d3.hex_65.Thm_BookProof_ChapterCoherentFidelity_fidelityC_self
-- name    : BookProof.ChapterCoherentFidelity.fidelityC_self
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:50:15.124845+00:00
-- url     : https://prove2.me/theorems/d3659dc8-6cd6-4ae5-a52d-384526d8a59b
-- title:
--   `BookProof.ChapterCoherentFidelity.fidelityC_self` (q : EuclideanSpace ℂ (Fin n)) : fidelityC q q = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentFidelity`.
--
--   `BookProof.ChapterCoherentFidelity.fidelityC_self` (q : EuclideanSpace ℂ (Fin n)) : fidelityC q q = 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentFidelity.fidelityC_self`.

-- Generated from ChapterCoherentFidelity.lean — theorem BookProof.ChapterCoherentFidelity.fidelityC_self
import Definitions.hex_65.hex_ea.Def_ChapterCoherentOverlapComplex
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
open BookProof.ChapterCoherentFidelity


open scoped BigOperators

noncomputable section


open BookProof.ChapterCoherentOverlapComplex BookProof.ChapterSoftmaxSharpness

variable {n m : ℕ}

theorem BookProof.ChapterCoherentFidelity.fidelityC_self (q : EuclideanSpace ℂ (Fin n)) : fidelityC q q = 1 := by sorry
