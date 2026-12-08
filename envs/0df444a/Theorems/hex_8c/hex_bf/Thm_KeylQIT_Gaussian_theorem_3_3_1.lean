-- Prove2me | Theorems.hex_8c.hex_bf.Thm_KeylQIT_Gaussian_theorem_3_3_1
-- name    : KeylQIT.Gaussian.theorem_3_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:20.385639+00:00
-- url     : https://prove2.me/theorems/8cbff1bb-016b-519f-8dec-f5d3be3df1a9
-- title:
--   Theorem 3.3.1 — a Gaussian state is separable iff $\alpha\ge\alpha_A\oplus\alpha_B$ for covariance matrices $\alpha_A,\alpha_B$
-- statement:
--   Let Alice have the modes $\iota_A$ and Bob the modes $\iota_B$ (finitely many, any number), and let $\rho$ be a Gaussian state on $L^2(\mathbb R^{\iota_A})\otimes L^2(\mathbb R^{\iota_B})$ with any mean $m$ and covariance matrix $\alpha$. Then $\rho$ is separable (in the trace-norm closure of the convex hull of product states) if and only if there are covariance matrices $\alpha_A$ of Alice and $\alpha_B$ of Bob (real symmetric with $\alpha_A+i\sigma_A\ge0$, $\alpha_B+i\sigma_B\ge0$) such that
--   $$\alpha\ge\begin{pmatrix}\alpha_A&0\\0&\alpha_B\end{pmatrix},$$
--   i.e. $\alpha-(\alpha_A\oplus\alpha_B)$ is positive semidefinite. Both directions are stated.
--
--   Differences from the source:
--   - encoding: d canonical degrees of freedom, H = L²(ℝ^d), phase space ℝ^{2d} with R_{2j−1} = Q_j, R_{2j} = P_j; bipartite V = V_A ⊕ V_B, H = H_A ⊗ H_B → modes as finite types ιA, ιB (any number, including none), L2 ι = L²(ℝ^ι), phase-space index ι × Fin 2 with (j,0) = Q_j, (j,1) = P_j, bipartite modes ιA ⊕ ιB with L²(ℝ^{ιA ⊕ ιB}) = L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB}); reason: Lean representation of the same objects
--   - encoding: density operator ρ ∈ S(H) → positive bounded operator with Σ_k ⟪b_k, ρ b_k⟫ = 1 in every orthonormal basis; reason: equivalent to positive, trace class, trace one
--   - reading: W(x) = exp(i x·σ·R) with [R_j, R_k] = −iσ_jk (3.57) → (W(x)g)(s) = exp(−iΣ_j(b_j s_j + a_j b_j/2)) g(s + a) for x = (a_j, b_j), i.e. exp(i(a·P − b·Q)) with [Q_j, P_k] = iδ_jk; reason: (3.57) with σ of (3.58) gives [Q_j, P_j] = −i, contradicting [Q_j, P_k] = iδ_jk on the same page; the chosen operators satisfy [Q_j, P_k] = iδ_jk and the Weyl relations (3.60) exactly as printed
--   - reading: "covariance matrix α" of a Gaussian state → the matrix α of (3.63) (real symmetric), tr(W(x)ρ) = Σ_k ⟪b_k, W(x)ρ b_k⟫ in every orthonormal basis; reason: (3.63) is the book's definition of a Gaussian state; with W(x) = exp(ix·σ·R) the second moments of (3.61) are σᵀασ instead of α, and both the condition α ≥ α_A ⊕ α_B and the class of covariance matrices are invariant under conjugation by the block diagonal orthogonal symplectic σ = σ_A ⊕ σ_B, so the statement is the same for either matrix
--   - reading: separable = trace-norm convergent convex sum of product states (footnote 5, extending Definition 2.2.5) → trace-norm closure of the convex hull of product states (published Dependency50.P33.IsSeparable, applied to the matrix of ρ in a product orthonormal basis); reason: the definition used by the source's references [144, 170] for Gaussian states (a separable Gaussian state is in general a continuous mixture of product states); it contains every trace-norm convergent convex sum
--   - reading: "covariance matrices α_A, α_B" → real symmetric matrices with α_A + iσ_A ≥ 0, α_B + iσ_B ≥ 0; reason: the properties (3.62) every correlation matrix has (p. 39); they are exactly the covariance matrices of states (of Gaussian states)
--   - encoding: α ≥ α_A ⊕ α_B → α − blockDiag α_A α_B positive semidefinite; reason: the matrix order
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 3.3.1, p. 40

import Definitions.hex_65.hex_71.Def_KeylQIT_Gaussian_Basic

open Complex
open scoped Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-- **Theorem 3.3.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 3.3.1, Eq. (3.66), p. 40). A Gaussian state `ρ` of a bipartite
system (Alice's modes `ιA`, Bob's modes `ιB`, any mean `m`) with covariance matrix `α` is
separable if and only if there are covariance matrices `α_A`, `α_B` (real symmetric,
`α_A + iσ_A ≥ 0`, `α_B + iσ_B ≥ 0`) with `α ≥ α_A ⊕ α_B`, i.e. `α − (α_A ⊕ α_B)` positive
semidefinite. Separability is the trace-norm closed convex hull of product states. -/
theorem theorem_3_3_1 {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) (m : (ιA ⊕ ιB) × Fin 2 → ℝ)
    (α : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) (hρ : IsGaussianState ρ m α) :
    IsSeparable ρ ↔
      ∃ (αA : Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ) (αB : Matrix (ιB × Fin 2) (ιB × Fin 2) ℝ),
        IsCovarianceMatrix αA ∧ IsCovarianceMatrix αB ∧ (α - blockDiag αA αB).PosSemidef := by sorry

end KeylQIT.Gaussian
