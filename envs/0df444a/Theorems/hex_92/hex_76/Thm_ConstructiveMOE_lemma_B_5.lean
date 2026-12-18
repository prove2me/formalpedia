-- Prove2me | Theorems.hex_92.hex_76.Thm_ConstructiveMOE_lemma_B_5
-- name    : ConstructiveMOE.lemma_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:23.753405+00:00
-- url     : https://prove2.me/theorems/92764c27-3e8c-5e96-95e9-9465cd07203a
-- title:
--   Lemma B.5 — the undamped Bell output $Z_0$: $Q_1\ge K^2/2$, $\operatorname{rank}Z_0\le Q_1^\ell$ and $H_p(Z_0)\le\ell H_p(b_1)$ for all $p\in[0,\infty]$
-- statement:
--   Consider $[F_k^\gamma]^\ell$ with $k,\gamma,\ell\ge1$, $K=2\gamma k$, the unitaries $W_s$ of (B.18) for an integer $m\ge1$, and the channel $[\Psi_0(\rho)]_{st}=\frac1N\operatorname{Tr}(W_s\rho W_t^*)$ ((1.6) with $F=I$). Let $Z_0:=(\Psi_0\otimes\Psi_0)(\rho_{12})$, $\rho_{12}=|\Omega_D\rangle\langle\Omega_D|$, and
--   $$b_1=\Big(\frac1K,\Big(\frac2{K^2}\Big)^{\times\frac{\gamma-1}{2\gamma}K^2},\Big(\frac1{K^2}\Big)^{\times(\frac{K^2}\gamma-K)}\Big),\qquad Q_1:=\frac{\gamma+1}{2\gamma}K^2-K+1\ge\frac{K^2}2.$$
--   Then for any $0\le p\le\infty$, $\operatorname{rank}Z_0\le Q_1^\ell$ and $H_p(Z_0)\le\ell H_p(b_1)$.
--
--   Differences from the source:
--   - encoding: $[F_k^\gamma]^\ell=\prod_\beta\prod_\alpha F_k^{(\alpha,\beta)}$, tuples $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)$ with $\xi_\beta\in\{\pm1\}$ → the group `Fin ℓ → Fin γ → FreeGroup (Fin k)`, tuples `Fin ℓ → Fin k × Fin γ × Bool` (`true` is $+1$), 0-based indices; reason: Lean convention; the same group and the same $N=(2\gamma k)^\ell$ tuples
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - encoding: orders $p\in[0,\infty]$ with $H_0,H_1,H_\infty$ defined as limits → `p : ℝ≥0∞` with $H_0=\log\operatorname{rank}$, $H_1=H$ (von Neumann), $H_\infty=-\log\|\cdot\|$ defined explicitly; reason: these are the values of the limits for density matrices; same instances
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
--   - encoding: $|\Omega_d\rangle=d^{-1/2}\sum_{j=1}^d|j\rangle\otimes|j\rangle$ in the standard basis → the standard basis of $\ell^2(G)\cong\mathbb C^G$ is the group-element basis $\{|g\rangle\}$; reason: the input space of $\Phi$ is $\ell^2(G)$, whose standard basis is indexed by $G$ (the basis in which $U_j$ and $F$ are real)
--   - encoding: the vector $b_1$ with multiplicities $\frac{\gamma-1}{2\gamma}K^2$ and $\frac{K^2}\gamma-K$ → a function on `Fin 1 ⊕ Fin ((γ−1)K²/(2γ)) ⊕ Fin (K²/γ − K)` with natural-number division; reason: $K=2\gamma k$ makes both divisions exact; same vector
--   - encoding: the inequality $Q_1\ge K^2/2$ printed inside (B.30) → a conjunct of the conclusion; reason: it is part of the lemma's display
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Lemma B.5, p. 18

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal

namespace ConstructiveMOE

/-- **Lemma B.5**, Shou–Gorshkov, arXiv:2609.23946v2, p. 18. Consider `[F_k^γ]^ℓ` (`k, γ, ℓ ≥ 1`),
`K = 2γk`, the Appendix B.2 unitaries `W_s` for an integer `m ≥ 1`, and the channel
`[Ψ₀(ρ)]_st = (1/N) Tr(W_s ρ W_t*)` ((1.6) with `F = I`). Let `Z₀ := (Ψ₀ ⊗ Ψ₀)(ρ₁₂)`,
`ρ₁₂ = |Ω_D⟩⟨Ω_D|`, and `b₁`, `Q₁` as in (B.29), (B.30). Then `Q₁ ≥ K²/2` (B.30), and for any
`0 ≤ p ≤ ∞`, `rank Z₀ ≤ Q₁^ℓ` and `H_p(Z₀) ≤ ℓ H_p(b₁)` (B.31). -/
theorem lemma_B_5 (k γ ℓ m : ℕ) [NeZero k] (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (Kpar k γ : ℝ) ^ 2 / 2 ≤ Q1 k γ ∧
    ((Z0 k γ ℓ m).rank : ℝ) ≤ Q1 k γ ^ ℓ ∧
    ∀ p : ℝ≥0∞, renyi p (Z0 k γ ℓ m) ≤ ℓ * renyiVec p (b1 k γ) := by sorry

end ConstructiveMOE
