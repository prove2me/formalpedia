-- Prove2me | Theorems.hex_55.hex_8f.Thm_ConstructiveMOE_proposition_B_4
-- name    : ConstructiveMOE.proposition_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:02.071117+00:00
-- url     : https://prove2.me/theorems/558f08a5-2186-5210-b50e-524062b5e346
-- title:
--   Proposition B.4 — small $H_{p,\min}(\Psi\otimes\Psi)$ on the Bell state: $\le\ell\log Q_1+2\cdot2^\ell\eta^{\min(p_0,1/2)}$ ($p_0\le p\le2$) and $\le H_p(Z_0)+4\eta N$ ($p\ge2$)
-- statement:
--   Appendix B parameters: $k,\gamma,\ell\ge1$, an integer $m\ge1$, $N=(2\gamma k)^\ell$, an integer $h>\sqrt{N(N-1)}$, $L>J$, $B>(4\gamma)^\ell$; $p_0>0$ and $0<\eta\le1/2$. Let $\rho_{12}=|\Omega_D\rangle\langle\Omega_D|$, $\Psi_0$ the channel (1.6) with $F=I$, $Z_0=(\Psi_0\otimes\Psi_0)(\rho_{12})$, and $Q_1$ as in (B.30). If $\eta N\le1/2$ and (B.23) $\tau_D(R)\le\eta^2/64$ holds, then
--   $$H_p((\Psi\otimes\Psi)(\rho_{12}))\le\ell\log Q_1+2\cdot2^\ell\eta^{\min(p_0,1/2)}\quad(p_0\le p\le2),\qquad H_p((\Psi\otimes\Psi)(\rho_{12}))\le H_p(Z_0)+4\eta N\quad(p\ge2),$$
--   the latter also at $p=\infty$.
--
--   Differences from the source:
--   - encoding: $[F_k^\gamma]^\ell=\prod_\beta\prod_\alpha F_k^{(\alpha,\beta)}$, tuples $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)$ with $\xi_\beta\in\{\pm1\}$ → the group `Fin ℓ → Fin γ → FreeGroup (Fin k)`, tuples `Fin ℓ → Fin k × Fin γ × Bool` (`true` is $+1$), 0-based indices; reason: Lean convention; the same group and the same $N=(2\gamma k)^\ell$ tuples
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{A_q\in\mathcal N_h}(T_{A_q}/L)^{2m}+\sum_{v\in\mathcal M_h}(L_v^*L_v/B)^{2m}$ (B.21) → the sums run over the net points (the finite sets $\mathcal N_h$, $\mathcal M_h$), as printed; reason: follows the display (B.21) literally
--   - encoding: the net $\mathcal N_h$ of $N\times N$ matrices uses pairs $a<b$ of indices in $[N]$ → the indices are the tuples $s$, ordered lexicographically; reason: the paper leaves the identification of tuples with $[N]$ implicit; the set $\mathcal N_h$ does not depend on the order (swapping $a,b$ maps $(x,y)$ to $(x,-y)$)
--   - reading: the case "$p\ge2$" → real $p\ge2$, plus a separate clause at $p=\infty$ (the limit of the $p\ge2$ bound); reason: $H_p$ at $p=\infty$ is defined as the limit (p. 1) and Theorem 1.3 uses the bound up to $p=\infty$; the limiting inequality follows from the same estimate
--   - encoding: linear maps $M_d(\mathbb C)\to M_k(\mathbb C)$ and their tensor product → functions on matrices; $\Phi\otimes\Phi$ is defined through matrix units, $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\Phi(E_{ab})\otimes\Psi(E_{ce})$; reason: for linear maps this is the tensor product on all of $M_d\otimes M_d$; same instances
--   - encoding: $|\Omega_d\rangle=d^{-1/2}\sum_{j=1}^d|j\rangle\otimes|j\rangle$ in the standard basis → the standard basis of $\ell^2(G)\cong\mathbb C^G$ is the group-element basis $\{|g\rangle\}$; reason: the input space of $\Phi$ is $\ell^2(G)$, whose standard basis is indexed by $G$ (the basis in which $U_j$ and $F$ are real)
--   - encoding: real orders $p$; the real number $\tau_D(R)$ → `ENNReal.ofReal p` for real `p`; the real part of the complex normalized trace; reason: Lean convention; $R$ is hermitian so its trace is real
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Proposition B.4, p. 17

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal

namespace ConstructiveMOE

/-- **Proposition B.4** (small `H_{p,min}(Ψ ⊗ Ψ)`), Shou–Gorshkov, arXiv:2609.23946v2, p. 17.
Appendix B parameters: `k, γ, ℓ ≥ 1`, an integer `m ≥ 1`, `N = (2γk)^ℓ`, an integer `h > √(N(N − 1))`,
`L > J`, `B > (4γ)^ℓ`; `p₀ > 0` and `0 < η ≤ 1/2`. Let `ρ₁₂ = |Ω_D⟩⟨Ω_D|`, `Ψ₀` the channel (1.6)
with `F = I`, `Z₀ = (Ψ₀ ⊗ Ψ₀)(ρ₁₂)` and `Q₁` as in (B.30). If `ηN ≤ 1/2` and (B.23)
`τ_D(R) ≤ η²/64` holds, then `H_p((Ψ ⊗ Ψ)(ρ₁₂)) ≤ ℓ log Q₁ + 2 · 2^ℓ η^{min(p₀, 1/2)}` for
`p₀ ≤ p ≤ 2`, and `H_p((Ψ ⊗ Ψ)(ρ₁₂)) ≤ H_p(Z₀) + 4ηN` for `p ≥ 2` (B.28), including its limit at
`p = ∞`. -/
theorem proposition_B_4 (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) (hL : Jconst k γ ℓ < L)
    (hB : (4 * (γ : ℝ)) ^ ℓ < B) (p0 η : ℝ) (hp0 : 0 < p0) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hηN : η * Npar k γ ℓ ≤ 1 / 2) (hR : (ntr (RB k γ ℓ m h L B)).re ≤ η ^ 2 / 64) :
    (∀ p : ℝ, p0 ≤ p → p ≤ 2 →
      renyi (ENNReal.ofReal p)
          (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
        ℓ * Real.log (Q1 k γ) + 2 * 2 ^ ℓ * η ^ (min p0 (1 / 2))) ∧
    (∀ p : ℝ, 2 ≤ p →
      renyi (ENNReal.ofReal p)
          (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
        renyi (ENNReal.ofReal p) (Z0 k γ ℓ m) + 4 * η * Npar k γ ℓ) ∧
    renyi ⊤ (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
      renyi ⊤ (Z0 k γ ℓ m) + 4 * η * Npar k γ ℓ := by sorry

end ConstructiveMOE
