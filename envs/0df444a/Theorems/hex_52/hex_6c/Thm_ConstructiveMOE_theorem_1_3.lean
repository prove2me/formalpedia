-- Prove2me | Theorems.hex_52.hex_6c.Thm_ConstructiveMOE_theorem_1_3
-- name    : ConstructiveMOE.theorem_1_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:35.123475+00:00
-- url     : https://prove2.me/theorems/526c1be1-479e-54fd-8ae7-df81f4238268
-- title:
--   Theorem 1.3 — explicit channels $\Psi$ with $2H_{p,\min}(\Psi)-H_{p,\min}(\Psi\otimes\Psi)>(\frac45\ell-6)\log2$ for every $p\in[p_0,\infty]$
-- statement:
--   Fix $p_0>0$ and $\ell\in\mathbb N$, $\ell\ge1$. Let $N=2^{17\ell}$ and $D=(3\cdot2^{336m(\ell,p_0)-2})^{16\ell}$, where
--   $$m(\ell,p_0)=4+\Big\lceil\max\Big\{\frac{\ell+7}{\min(p_0,1/2)},17\ell+7\Big\}\Big\rceil+(17\ell+5)2^{34\ell-1}.$$
--   The explicit unitaries $W_1,\dots,W_N\in U(D)$ and the hermitian $F\in M_D(\mathbb C)$ of Section B.2 (with the B.4 parameters $\gamma=16$, $k=2^{12}$, $L=2J$, $B=2\cdot64^\ell$, $h=8N$, $m=m(\ell,p_0)$) are such that the channel $\Psi:M_D(\mathbb C)\to M_N(\mathbb C)$,
--   $$[\Psi(\rho)]_{st}=\frac1N\operatorname{Tr}(W_sF\rho FW_t^*)+\frac{\delta_{st}}N\operatorname{Tr}((I-F^2)\rho),$$
--   satisfies, for every $p\in[p_0,\infty]$,
--   $$2H_{p,\min}(\Psi)-H_{p,\min}(\Psi\otimes\Psi)>\Big(\frac45\ell-6\Big)\log2.$$
--
--   Differences from the source:
--   - reading: "there are explicit unitaries $W_1,\dots,W_N\in U(D)$ and a hermitian $F$, defined in Section B.2, such that …" → the statement about the specific $W_s$ (B.18) and $F$ (B.21) with the B.4 parameters, as a conjunction: $N$ tuples, $|G|=D$, every $W_s$ unitary, $F$ hermitian, and the gap inequality; reason: the theorem is about the written construction; an existential would not be the explicit claim
--   - reading: $\ell\in\mathbb N$ → $\ell\ge1$; reason: at $\ell=0$ the exponent $34\ell-1$ in (1.5) is negative and $m$ is not an integer; the construction needs $\ell\ge1$
--   - reading: "which is $\Omega(\ell(p_0^{-1}+2^{34\ell}))$" → not stated; reason: an informal size remark about $m$, not part of the claim
--   - encoding: the ceiling of the positive real $\max\{\dots\}$ → `Nat.ceil`; reason: equal to the integer ceiling for positive arguments
--   - encoding: outputs indexed by $s,t\in\{1,\dots,N\}$ → outputs indexed by the $N=2^{17\ell}$ tuples $s$ of Appendix B.1; reason: the paper indexes $W_s$ by these tuples; relabelling the output basis changes no entropy
--   - encoding: $[F_k^\gamma]^\ell=\prod_\beta\prod_\alpha F_k^{(\alpha,\beta)}$, tuples $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)$ with $\xi_\beta\in\{\pm1\}$ → the group `Fin ℓ → Fin γ → FreeGroup (Fin k)`, tuples `Fin ℓ → Fin k × Fin γ × Bool` (`true` is $+1$), 0-based indices; reason: Lean convention; the same group and the same $N=(2\gamma k)^\ell$ tuples
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{A_q\in\mathcal N_h}(T_{A_q}/L)^{2m}+\sum_{v\in\mathcal M_h}(L_v^*L_v/B)^{2m}$ (B.21) → the sums run over the net points (the finite sets $\mathcal N_h$, $\mathcal M_h$), as printed; reason: follows the display (B.21) literally
--   - encoding: the net $\mathcal N_h$ of $N\times N$ matrices uses pairs $a<b$ of indices in $[N]$ → the indices are the tuples $s$, ordered lexicographically; reason: the paper leaves the identification of tuples with $[N]$ implicit; the set $\mathcal N_h$ does not depend on the order (swapping $a,b$ maps $(x,y)$ to $(x,-y)$)
--   - encoding: $H_{\min}$ and $H_{p,\min}$ as a minimum over density matrices → infimum (`⨅`) over all density matrices of the input space (entangled inputs included for the two-use channel); reason: the minimum is attained (compact domain, continuous entropy), and outputs of a channel are density matrices with entropy $\ge 0$, so the infimum is the minimum
--   - encoding: orders $p\in[0,\infty]$ with $H_0,H_1,H_\infty$ defined as limits → `p : ℝ≥0∞` with $H_0=\log\operatorname{rank}$, $H_1=H$ (von Neumann), $H_\infty=-\log\|\cdot\|$ defined explicitly; reason: these are the values of the limits for density matrices; same instances
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Theorem 1.3, p. 3

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_94.hex_51.Def_ConstructiveMOE_ParamsB

open Matrix
open scoped ENNReal

namespace ConstructiveMOE

/-- **Theorem 1.3**, Shou–Gorshkov, arXiv:2609.23946v2, p. 3. Fix `p₀ > 0` and `ℓ ∈ N` (`ℓ ≥ 1`). Let
`N = 2^{17ℓ}` and `D = (3 · 2^{336 m(ℓ,p₀) − 2})^{16ℓ}` with
`m(ℓ, p₀) = 4 + ⌈max{(ℓ + 7)/min(p₀, 1/2), 17ℓ + 7}⌉ + (17ℓ + 5) 2^{34ℓ−1}` (1.5). The explicit
unitaries `W_1, …, W_N ∈ U(D)` and the hermitian `F ∈ M_D(C)` of Section B.2 (with the B.4
parameters `γ = 16`, `k = 2^12`, `L = 2J`, `B = 2 · 64^ℓ`, `h = 8N`, `m = m(ℓ, p₀)`) are such that the
channel `Ψ : M_D(C) → M_N(C)`, `[Ψ(ρ)]_st = (1/N) Tr(W_s F ρ F W_t*) + (δ_st/N) Tr((I − F²)ρ)` (1.6),
satisfies `2 H_{p,min}(Ψ) − H_{p,min}(Ψ ⊗ Ψ) > ((4/5)ℓ − 6) log 2` for every `p ∈ [p₀, ∞]` (1.7).
The output basis is indexed by the `N` tuples `s`. -/
theorem theorem_1_3 (p0 : ℝ) (hp0 : 0 < p0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Fintype.card (Tup kB gammaB ℓ) = 2 ^ (17 * ℓ) ∧
    Fintype.card (GB kB gammaB ℓ (mParam ℓ p0)) = (3 * 2 ^ (336 * mParam ℓ p0 - 2)) ^ (16 * ℓ) ∧
    (∀ s, W13 ℓ p0 s ∈ Matrix.unitaryGroup (GB kB gammaB ℓ (mParam ℓ p0)) ℂ) ∧
    (F13 ℓ p0).IsHermitian ∧
    ∀ p : ℝ≥0∞, ENNReal.ofReal p0 ≤ p →
      2 * Hpmin p (Psi13 ℓ p0) - Hpmin p (tensorMap (Psi13 ℓ p0) (Psi13 ℓ p0)) >
        (4 / 5 * (ℓ : ℝ) - 6) * Real.log 2 := by sorry

end ConstructiveMOE
