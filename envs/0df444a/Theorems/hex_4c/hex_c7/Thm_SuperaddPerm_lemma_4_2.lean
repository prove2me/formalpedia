-- Prove2me | Theorems.hex_4c.hex_c7.Thm_SuperaddPerm_lemma_4_2
-- name    : SuperaddPerm.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:58.823726+00:00
-- url     : https://prove2.me/theorems/4cc75a9d-3938-50bf-88cb-52178f2af32d
-- title:
--   Lemma 4.2 — support-polynomial representation: $\lambda_{\max}\Gamma^\sigma_N(A)=\lambda_{\max}p_A(U_N)$, $h_{K_{k,t}}(A)=\lambda_{\max}p_A(L)$, $\|A_w(A)\|_F\le k^2m^2\sqrt\ell$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. For every $A=A^*\in M_k$,
--
--   $$\lambda_{\max}(\Gamma^\sigma_N(A))=\lambda_{\max}(p_A(U_N))\qquad(147)$$
--
--   for every $N\ge2$ and every tuple $\sigma_N$ ($\Gamma^\sigma_N(A)$ in the corner with unit $P^\sigma_N$, $p_A(U_N)$ on $\mathbb C^{r_0}\otimes(\mathbb C^N)^\circ$), and
--
--   $$h_{K_{k,t}}(A)=\lambda_{\max}(p_A(L))\qquad(148)$$
--
--   with $L$ the left regular generators on $\ell^2(F_\Theta)$. Moreover, with $s=|\Theta|=k^2m^2$ and $R_0=s\sqrt\ell$ (149), $\max_{|w|\le2}\|A_w(A)\|_F\le R_0$ whenever $\|A\|\le1$ (150).
--
--   Differences from the source:
--   - encoding: max_{|w|≤2} ‖A_w(A)‖_F ≤ R₀ → ‖A_w(A)‖_F ≤ R₀ for every w ∈ F_Θ; reason: A_w(A) = 0 for |w| > 2, so the two are the same
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
--   - encoding: Section 4 phase family (R_ξ) ⊆ U(ℓ) with the rectangle identity; Z_k → R : Θ → M_ℓ with IsPhaseFamily R (unitary and RectangleIdentity); ℤ_k as Fin k (addition mod k); reason: literal transcription of the Section 4 standing assumption; same instances
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Lemma 4.2, p. 22

import Definitions.hex_39.hex_41.Def_SuperaddPerm_SupportPoly

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Lemma 4.2 (Support-polynomial representation), arXiv:2608.25961v2, p. 22. Let `k, m ≥ 2`,
`1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity. For every
`A = A* ∈ M_k`: `λ_max(Γ^σ_N(A)) = λ_max(p_A(U_N))` for every `N ≥ 2` and every tuple `σ_N` (147),
where `Γ^σ_N(A)` is viewed in the corner with unit `P^σ_N` and `p_A(U_N)` acts on
`ℂ^{r₀} ⊗ (ℂ^N)°`; `h_{K_{k,t}}(A) = λ_max(p_A(L))` (148), `L` the left regular generators on
`ℓ²(F_Θ)`; and, with `s = |Θ| = k²m²` and `R₀ = s√ℓ` (149), every coefficient of `p_A` satisfies
`‖A_w(A)‖_F ≤ R₀` whenever `‖A‖ ≤ 1` (150). -/
theorem lemma_4_2 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) :
    (∀ (N : ℕ), 2 ≤ N → ∀ (σ : Theta k m → Equiv.Perm (Fin N)) (A : Matrix (Fin k) (Fin k) ℂ),
      A.IsHermitian → lamMaxN q R σ (GammaN q R σ A) = maxSpec ((pA q R A).eval (Utuple σ))) ∧
    (∀ A : Matrix (Fin k) (Fin k) ℂ, A.IsHermitian →
      supportFn (Kbody k ((q : ℝ) / m)) A = maxSpec ((pA q R A).eval (Ltuple (Theta k m)))) ∧
    (∀ A : Matrix (Fin k) (Fin k) ℂ, A.IsHermitian → opNorm A ≤ 1 →
      ∀ w, frob (pA q R A w) ≤ ((k ^ 2 * m ^ 2 : ℕ) : ℝ) * Real.sqrt ℓ) := by sorry

end SuperaddPerm
