-- Prove2me | Theorems.hex_b4.hex_7f.Thm_ExactEmbezzlement_lemma_4_3
-- name    : ExactEmbezzlement.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:46.480982+00:00
-- url     : https://prove2.me/theorems/b47f8c21-1f2d-56e1-b93c-8040c6d61310
-- title:
--   Lemma 4.3 — an implementing unitary with $\omega(u(t))\neq0$ forces $t\in H_\varphi$
-- statement:
--   Let $(R,\psi)$ be a monopartite exact embezzlement protocol for $\varphi$ in $(M,H)$ with $\psi$ separating for $M$, $\omega$ its marginal and $V_j=R_{j0}^*$. Let $t\in\mathbb R$ and $u(t)\in M$ a unitary with $u(t)V_ju(t)^*=\alpha_j^{-2it}V_j$ for all $j$. If $\omega(u(t))\neq0$ then
--   $$t\in H_\varphi=\bigcap_j\Big(-\frac{\pi}{\log\alpha_j}\Big)\mathbb Z .$$
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Lemma 4.3, p. 24 (PDF page 24)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_7a.hex_10.Def_ExactEmbezzlement_Classification

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Lemma 4.3 (arXiv:2605.22713v2, p. 24): for a monopartite protocol with `ψ` separating for `M`,
`V_j = R_{j0}^*` and `t ∈ ℝ`, if a unitary `u ∈ M` satisfies `u V_j u^* = α_j^{-2it} V_j` for all `j`
and `ω(u) ≠ 0`, then `t ∈ H_φ`. -/
theorem lemma_4_3 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ) (t : ℝ) (u : H →L[ℂ] H) (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H))
    (hconj : ∀ j, u * star (R j φ.zero) * star u =
      (((φ.α j : ℝ) : ℂ) ^ ((-2 : ℂ) * Complex.I * (t : ℂ))) • star (R j φ.zero))
    (hω : marginal ψ u ≠ 0) : t ∈ Hphi φ := by sorry

end ExactEmbezzlement
