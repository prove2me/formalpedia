-- Prove2me | Theorems.hex_c9.hex_8f.Thm_ConstructiveMOE_proposition_B_3
-- name    : ConstructiveMOE.proposition_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:45.415565+00:00
-- url     : https://prove2.me/theorems/c98ff1e9-1b87-53b7-8148-02e7c35d1e81
-- title:
--   Proposition B.3 — large $H_{p,\min}(\Psi)$: $H_p(\Psi(\rho))\ge\log N-\log A_\ell$ ($0<p\le2$) and $\ge\log N-\frac{\log A_\ell}{p-1}-\frac{p-2}{p-1}\log B_\ell$ ($p\ge2$)
-- statement:
--   Appendix B parameters: $k,\gamma,\ell\ge1$, an integer $m\ge1$, $N=(2\gamma k)^\ell$, $r=N(N-1)$, an integer $h>\sqrt r$ (the nets $\mathcal N_h$, $\mathcal M_h$ of (B.21) then have radius $\varepsilon=\sqrt r/h<1$), $L>J$ and $B>(4\gamma)^\ell$. Let $A_\ell:=1+\frac{L^2}{N(1-\varepsilon)^2}$, $B_\ell:=1+\frac B{(1-\varepsilon)^2}$. Then for any density matrix $\rho$,
--   $$H_p(\Psi(\rho))\ge\log N-\log A_\ell\quad(0<p\le2),\qquad H_p(\Psi(\rho))\ge\log N-\frac1{p-1}\log A_\ell-\frac{p-2}{p-1}\log B_\ell\quad(p\ge2),$$
--   and at $p=\infty$, $H_\infty(\Psi(\rho))\ge\log N-\log B_\ell$.
--
--   Differences from the source:
--   - encoding: $[F_k^\gamma]^\ell=\prod_\beta\prod_\alpha F_k^{(\alpha,\beta)}$, tuples $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)$ with $\xi_\beta\in\{\pm1\}$ → the group `Fin ℓ → Fin γ → FreeGroup (Fin k)`, tuples `Fin ℓ → Fin k × Fin γ × Bool` (`true` is $+1$), 0-based indices; reason: Lean convention; the same group and the same $N=(2\gamma k)^\ell$ tuples
--   - encoding: generators $a_j=P^jQP^{-j}$ indexed by $j=1,\dots,k$ → indexed by `i : Fin k` with $j=i+1$; reason: Lean convention; same matrices, relabelled index
--   - reading: $R=\sum_{A_q\in\mathcal N_h}(T_{A_q}/L)^{2m}+\sum_{v\in\mathcal M_h}(L_v^*L_v/B)^{2m}$ (B.21) → the sums run over the net points (the finite sets $\mathcal N_h$, $\mathcal M_h$), as printed; reason: follows the display (B.21) literally
--   - encoding: the net $\mathcal N_h$ of $N\times N$ matrices uses pairs $a<b$ of indices in $[N]$ → the indices are the tuples $s$, ordered lexicographically; reason: the paper leaves the identification of tuples with $[N]$ implicit; the set $\mathcal N_h$ does not depend on the order (swapping $a,b$ maps $(x,y)$ to $(x,-y)$)
--   - reading: the case "$p\ge2$" → real $p\ge2$, plus a separate clause at $p=\infty$ (the limit of the $p\ge2$ bound); reason: $H_p$ at $p=\infty$ is defined as the limit (p. 1) and Theorem 1.3 uses the bound up to $p=\infty$; the limiting inequality follows from the same estimate
--   - encoding: real orders $p$ → `ENNReal.ofReal p` for real `p`; reason: Lean convention; same instances
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Proposition B.3, p. 17

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal

namespace ConstructiveMOE

/-- **Proposition B.3** (large `H_{p,min}(Ψ)`), Shou–Gorshkov, arXiv:2609.23946v2, p. 17. Appendix B
parameters: `k, γ, ℓ ≥ 1`, an integer `m ≥ 1`, `N = (2γk)^ℓ`, `r = N(N − 1)`, an integer `h > √r`
(so the nets `N_h`, `M_h` have radius `ε = √r/h < 1`), `L > J`, `B > (4γ)^ℓ`. With
`A_ℓ := 1 + L²/(N(1 − ε)²)` and `B_ℓ := 1 + B/(1 − ε)²` (B.24), for every density matrix `ρ`,
`H_p(Ψ(ρ)) ≥ log N − log A_ℓ` for `0 < p ≤ 2`, and
`H_p(Ψ(ρ)) ≥ log N − (1/(p − 1)) log A_ℓ − ((p − 2)/(p − 1)) log B_ℓ` for `p ≥ 2` (B.25), including
its limit `H_∞(Ψ(ρ)) ≥ log N − log B_ℓ` at `p = ∞`. -/
theorem proposition_B_3 (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) (hL : Jconst k γ ℓ < L)
    (hB : (4 * (γ : ℝ)) ^ ℓ < B)
    (ρ : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) (hρ : IsDensity ρ) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Real.log (Npar k γ ℓ) - Real.log (Aell k γ ℓ h L) ≤
        renyi (ENNReal.ofReal p) (Psi k γ ℓ m h L B ρ)) ∧
    (∀ p : ℝ, 2 ≤ p →
      Real.log (Npar k γ ℓ) - 1 / (p - 1) * Real.log (Aell k γ ℓ h L) -
          (p - 2) / (p - 1) * Real.log (Bell k γ ℓ h B) ≤
        renyi (ENNReal.ofReal p) (Psi k γ ℓ m h L B ρ)) ∧
    Real.log (Npar k γ ℓ) - Real.log (Bell k γ ℓ h B) ≤ renyi ⊤ (Psi k γ ℓ m h L B ρ) := by sorry

end ConstructiveMOE
