-- Prove2me | Theorems.hex_7b.hex_e7.Thm_ExactEmbezzlement_lemma_3_1
-- name    : ExactEmbezzlement.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:28.639787+00:00
-- url     : https://prove2.me/theorems/7be7f136-5ab1-514c-9087-a1f018a16c6f
-- title:
--   Lemma 3.1 — $\omega(R_\mu)=0$ for non-empty words
-- statement:
--   Let $(R,\psi)$ be a monopartite exact embezzlement protocol for $\varphi$ in $(M,H)$ with marginal $\omega$. For every non-empty word $\mu=\mu_1\cdots\mu_m$ in $\{0,\dots,d-1\}$,
--   $$\omega(R_\mu)=0,\qquad R_\mu=R_{\mu_1,0}\cdots R_{\mu_m,0}.$$
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 3.1, p. 18 (PDF page 18)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Lemma 3.1 (arXiv:2605.22713v2, p. 18): for a monopartite protocol `(R, ψ)` and a non-empty
word `μ = μ_1 ⋯ μ_m`, `ω(R_μ) = 0`, where `R_μ = R_{μ_1,0} ⋯ R_{μ_m,0}`. -/
theorem lemma_3_1 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (h : IsMonopartite M φ R ψ) (μ : List (Fin d)) (hμ : μ ≠ []) :
    marginal ψ (wordProd (fun i => R i φ.zero) μ) = 0 := by sorry

end ExactEmbezzlement
