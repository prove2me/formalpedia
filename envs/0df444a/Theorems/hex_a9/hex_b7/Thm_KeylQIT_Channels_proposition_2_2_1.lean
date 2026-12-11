-- Prove2me | Theorems.hex_a9.hex_b7.Thm_KeylQIT_Channels_proposition_2_2_1
-- name    : KeylQIT.Channels.proposition_2_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:35.576212+00:00
-- url     : https://prove2.me/theorems/a9b7c270-6d90-530f-b998-3f909bc1faac
-- title:
--   Proposition 2.2.1 (corrected: uniqueness up to unitaries within equal Schmidt coefficients) — Schmidt decomposition of every vector of $H\otimes K$
-- statement:
--   Let $H$ and $K$ be finite-dimensional Hilbert spaces and $\Psi\in H\otimes K$.
--
--   1. (Existence) There are orthonormal systems $\varphi_1,\dots,\varphi_r$ of $H$ and $\psi_1,\dots,\psi_r$ of $K$ (not necessarily bases: $r$ may be smaller than $\dim H$ and $\dim K$) and numbers $\lambda_j>0$ with $\Psi=\sum_j\sqrt{\lambda_j}\,\varphi_j\otimes\psi_j$.
--   2. (Uniqueness) If $(\lambda_j,\varphi_j,\psi_j)_{j\le r}$ and $(\lambda'_k,\varphi'_k,\psi'_k)_{k\le r'}$ are two such decompositions of $\Psi$, there is a unitary $r\times r'$ matrix $U$ (so $r=r'$) with $U_{jk}\ne0\Rightarrow\lambda_j=\lambda'_k$, $\varphi'_k=\sum_jU_{jk}\varphi_j$ and $\psi'_k=\sum_j\overline{U_{jk}}\psi_j$. In particular the coefficients $\lambda_j$ are determined by $\Psi$ with multiplicity, and the vectors are determined up to a unitary acting within each set of equal coefficients.
--
--   Differences from the source:
--   - correction: "The φj and ψj are uniquely determined by Ψ" → any two Schmidt decompositions are related by a unitary U with U_jk ≠ 0 → λ_j = λ′_k, φ′_k = Σ_j U_jk φ_j, ψ′_k = Σ_j conj(U_jk) ψ_j (so the λ_j are unique with multiplicity); reason: false as printed: Ψ = e1⊗e1 + e2⊗e2 also equals Σ_j (Ue_j)⊗(Ū e_j) for every unitary U (e.g. the basis (e1±e2)/√2), and even with distinct coefficients φ_j ↦ e^{iθ}φ_j, ψ_j ↦ e^{−iθ}ψ_j gives another decomposition; the proof (p. 16) determines φ_j only as eigenvectors of tr_K|Ψ⟩⟨Ψ|, which are unique exactly up to a unitary within each eigenspace, and then ψ_j = λ_j^{−1/2}ψ″_j
--   - reading: Schmidt coefficients √λj with λj unspecified → λ_j > 0; reason: the proof divides by λ_j^{1/2} (ψ_j = λ_j^{−1/2}ψ″_j, p. 16), so only positive eigenvalues occur; zero terms contribute nothing and allowing them would make n and the uniqueness clause meaningless
--   - encoding: finite-dimensional Hilbert spaces H, K, … (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × m); operators are matrices, V* is the conjugate transpose; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 2.2.1, p. 16

import Mathlib
import Definitions.hex_3e.hex_fe.Def_KeylQIT_Channels_IsSchmidtDecomposition

open scoped Matrix

namespace KeylQIT.Channels

/-- **Proposition 2.2.1 (Schmidt decomposition)**, Keyl, *Fundamentals of Quantum Information
Theory*, arXiv:quant-ph/0202122v1, p. 16 (corrected uniqueness clause).

1. Every `Ψ ∈ H ⊗ K` has a Schmidt decomposition `Ψ = ∑_j √λ_j φ_j ⊗ ψ_j` with orthonormal
   systems `φ_j` of `H`, `ψ_j` of `K` and `λ_j > 0` (`r` may be smaller than `dim H`, `dim K`;
   `Ψ = 0` has `r = 0`).
2. Uniqueness: any two Schmidt decompositions of `Ψ` are related by a unitary `U` that only mixes
   indices with equal coefficients (`U_{jk} ≠ 0 → λ_j = λ'_k`, so the `λ_j` agree with
   multiplicity), with `φ'_k = ∑_j U_{jk} φ_j` and `ψ'_k = ∑_j conj(U_{jk}) ψ_j`. -/
theorem proposition_2_2_1 {n m : Type} [Fintype n] [Fintype m] (Ψ : n × m → ℂ) :
    (∃ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ),
      IsSchmidtDecomposition Ψ lam φ ψ) ∧
    (∀ (r r' : ℕ) (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ)
      (lam' : Fin r' → ℝ) (φ' : Fin r' → n → ℂ) (ψ' : Fin r' → m → ℂ),
      IsSchmidtDecomposition Ψ lam φ ψ → IsSchmidtDecomposition Ψ lam' φ' ψ' →
      ∃ U : Matrix (Fin r) (Fin r') ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        (∀ j k, U j k ≠ 0 → lam j = lam' k) ∧
        (∀ k, φ' k = ∑ j, U j k • φ j) ∧
        (∀ k, ψ' k = ∑ j, star (U j k) • ψ j)) := by sorry

end KeylQIT.Channels
