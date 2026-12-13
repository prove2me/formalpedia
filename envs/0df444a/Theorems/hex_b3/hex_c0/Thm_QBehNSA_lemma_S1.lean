-- Prove2me | Theorems.hex_b3.hex_c0.Thm_QBehNSA_lemma_S1
-- name    : QBehNSA.lemma_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:44.213912+00:00
-- url     : https://prove2.me/theorems/b3c02d5b-5794-5259-90f4-aaedd3fa5330
-- title:
--   Lemma S1 — spectral reflection: $\lambda\in\operatorname{spec}(P+Q)\cap(0,2)\Rightarrow2-\lambda\in\operatorname{spec}(P+Q)$
-- statement:
--   If $P,Q$ are orthogonal projections (selfadjoint idempotents, not assumed to commute) on a nonzero complex Hilbert space and $\lambda\in\operatorname{spec}(P+Q)\cap(0,2)$, then $2-\lambda\in\operatorname{spec}(P+Q)$. The spectrum is that of the bounded operator $P+Q$.
--
--   Differences from the source: none.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Lemma S1, p. 6

import Mathlib

namespace QBehNSA

/-- **Lemma S1 (Spectral reflection).** arXiv:2609.18865v1, Lemma S1, p. 6. If `P`, `Q` are
orthogonal projections (selfadjoint idempotents, not assumed to commute) on a nonzero complex
Hilbert space and `λ ∈ spec(P + Q) ∩ (0, 2)`, then `2 − λ ∈ spec(P + Q)`. The spectrum is the
spectrum of the bounded operator in the Banach algebra `H →L[ℂ] H`. -/
theorem lemma_S1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (P Q : H →L[ℂ] H) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (lam : ℝ) (h0 : 0 < lam) (h2 : lam < 2) (hlam : (lam : ℂ) ∈ spectrum ℂ (P + Q)) :
    ((2 - lam : ℝ) : ℂ) ∈ spectrum ℂ (P + Q) := by sorry

end QBehNSA
