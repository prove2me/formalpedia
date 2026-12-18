-- Prove2me | Theorems.hex_73.hex_f2.Thm_ExactEmbezzlement_proposition_4_1
-- name    : ExactEmbezzlement.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:20.53132+00:00
-- url     : https://prove2.me/theorems/73f2f52b-8876-5105-9498-e0e947e254e4
-- title:
--   Proposition 4.1 — eigenvectors of the modular operator
-- statement:
--   Let $(R,\psi)$ exactly embezzle $\varphi$ in $(M,H)$ with $\psi$ cyclic and separating for $M$, $V_j=R_{j0}^*$; let $T\in M'\otimes M_d$ be a contraction with $(R,T,\psi)$ a bipartite exact embezzlement protocol and $W_j=T_{j0}^*$. For all finite words $\mu,\nu$,
--   $$\Delta_\psi(V_\mu V_\nu^*\psi)=\Big(\frac{\alpha_\mu}{\alpha_\nu}\Big)^2V_\mu V_\nu^*\psi,\qquad J(V_\mu V_\nu^*\psi)=W_\mu W_\nu^*\psi .$$
--   In particular the closure of $\mathcal O_d\psi$, with $\mathcal O_d=C^*(V_0,\dots,V_{d-1})$, has an orthonormal basis of eigenvectors of $\Delta_\psi$.
--
--   Differences from the source:
--   - generalization: T a contraction obtained in Theorem 2.9 → every contraction T ∈ M′ ⊗ M_d with (R, T, ψ) a bipartite protocol; reason: the proof uses only Lemma 3.3, valid for every such T; the T of Theorem 2.9 is one of them
--   - encoding: Δ_ψ, J and "orthonormal basis of eigenvectors" → the graph of S^*S (`deltaGraph`), every J satisfying `IsModularConjugation`, and an orthonormal set in the closure of O_dψ with dense span whose elements are eigenvectors; reason: graph form of unbounded operators; J is unique
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 4.1, p. 23 (PDF page 23)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_07.hex_02.Def_ExactEmbezzlement_Modular

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 4.1 (arXiv:2605.22713v2, p. 23), for every contraction `T ∈ M' ⊗ M_d` making
`(R, T, ψ)` a bipartite protocol: with `V_j = R_{j0}^*`, `W_j = T_{j0}^*` and `ψ` cyclic and
separating for `M`, (4.1) `Δ_ψ(V_μ V_ν^* ψ) = (α_μ/α_ν)² V_μ V_ν^* ψ`, (4.2) `J(V_μ V_ν^* ψ) = W_μ W_ν^* ψ`,
and the closure of `O_d ψ` (`O_d = C^*(V_0, …, V_{d-1})`) has an orthonormal basis of eigenvectors
of `Δ_ψ`. -/
theorem proposition_4_1 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hcyc : IsCyclic (M : Set (H →L[ℂ] H)) ψ) (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ)
    (hT : IsBipartite M φ R T ψ) :
    let V : Fin d → H →L[ℂ] H := fun j => star (R j φ.zero)
    let W : Fin d → H →L[ℂ] H := fun j => star (T j φ.zero)
    let K0 : Submodule ℂ H := (Submodule.span ℂ ((fun x : H →L[ℂ] H => x ψ) ''
      (StarAlgebra.adjoin ℂ (Set.range V) : Set (H →L[ℂ] H)))).topologicalClosure
    (∀ μ ν : List (Fin d),
      ((wordProd V μ * star (wordProd V ν)) ψ,
        (((wordCoeff φ μ / wordCoeff φ ν) ^ 2 : ℝ) : ℂ) • (wordProd V μ * star (wordProd V ν)) ψ)
        ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ) ∧
    (∀ J : H → H, IsModularConjugation (M : Set (H →L[ℂ] H)) ψ J →
      ∀ μ ν : List (Fin d),
        J ((wordProd V μ * star (wordProd V ν)) ψ) = (wordProd W μ * star (wordProd W ν)) ψ) ∧
    ∃ B : Set H, Orthonormal ℂ (Subtype.val : B → H) ∧ B ⊆ K0 ∧
      (Submodule.span ℂ B).topologicalClosure = K0 ∧
      ∀ b ∈ B, ∃ c : ℂ, (b, c • b) ∈ deltaGraph (M : Set (H →L[ℂ] H)) ψ := by sorry

end ExactEmbezzlement
