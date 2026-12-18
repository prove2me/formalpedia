-- Prove2me | Theorems.hex_a3.hex_93.Thm_ExactEmbezzlement_theorem_2_9
-- name    : ExactEmbezzlement.theorem_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:14.63049+00:00
-- url     : https://prove2.me/theorems/a39396da-8923-58ab-8f83-3619856ada96
-- title:
--   Theorem 2.9 — monopartite equals bipartite exact embezzlement
-- statement:
--   Let $\psi$ be a unit vector and $R\in M_d\otimes M$ a contraction. Then $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$ if and only if there is a contraction $T\in M'\otimes M_d$ such that $(R,T,\psi)$ exactly embezzles $\varphi$ in $(M,M',H)$.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 2.9, p. 11 (PDF page 11)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Theorem 2.9 (arXiv:2605.22713v2, p. 11): for a contraction `R ∈ M_d ⊗ M` and a unit vector
`ψ`, `(R, ψ)` exactly embezzles `φ` in `(M, H)` iff some contraction `T ∈ M' ⊗ M_d` makes
`(R, T, ψ)` exactly embezzle `φ` in `(M, M', H)`. -/
theorem theorem_2_9 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hRc : IsContraction R) (hψ : ‖ψ‖ = 1) :
    IsMonopartite M φ R ψ ↔ ∃ T : BlockMat d H, IsBipartite M φ R T ψ := by sorry

end ExactEmbezzlement
