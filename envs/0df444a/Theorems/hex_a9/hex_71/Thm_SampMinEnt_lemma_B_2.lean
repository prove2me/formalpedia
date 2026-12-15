-- Prove2me | Theorems.hex_a9.hex_71.Thm_SampMinEnt_lemma_B_2
-- name    : SampMinEnt.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:08:14.369593+00:00
-- url     : https://prove2.me/theorems/a97118f8-fa70-531f-83f7-e2f1ee6cdf4d
-- title:
--   Lemma B.2, p. 46 — projectors: $\operatorname{supp}P\subseteq\operatorname{supp}P'\Rightarrow P\le P'$, and $P\le P'\Rightarrow PP'=P'P=P$
-- statement:
--   Let $P,P'$ be orthogonal projectors on a finite-dimensional Hilbert space. (i) If $\operatorname{supp}P\subseteq\operatorname{supp}P'$ (ranges), then $P\le P'$. (ii) If $P\le P'$, then $PP'=P'P=P$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: projectors on a Hilbert space H → Hermitian idempotent matrices on ℂ^ι, ι finite; supp P is the range of P; reason: finite-dimensional standing assumption (p. 15); the support of a projector is its range
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma B.2, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma B.2, p. 46: "Let P and P′ be two projectors on a Hilbert
space H. Then (i) If supp P ⊆ supp P′, then P ≤ P′. (ii) If P ≤ P′, then PP′ = P′P = P."
-/

namespace SampMinEnt

/-- Lemma B.2. For orthogonal projectors `P, P′` on a finite-dimensional Hilbert space:
(i) `supp P ⊆ supp P′` (ranges) implies `P ≤ P′`; (ii) `P ≤ P′` implies `P P′ = P′ P = P`. -/
theorem lemma_B_2 {ι : Type} [Fintype ι] [DecidableEq ι] (P P' : Matrix ι ι ℂ) (hP : IsProj P)
    (hP' : IsProj P') :
    (LinearMap.range (Matrix.mulVecLin P) ≤ LinearMap.range (Matrix.mulVecLin P') →
        LoewnerLE P P') ∧
      (LoewnerLE P P' → P * P' = P ∧ P' * P = P) := by sorry

end SampMinEnt
