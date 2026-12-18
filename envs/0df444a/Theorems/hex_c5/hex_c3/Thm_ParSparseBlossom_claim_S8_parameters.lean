-- Prove2me | Theorems.hex_c5.hex_c3.Thm_ParSparseBlossom_claim_S8_parameters
-- name    : ParSparseBlossom.claim_S8_parameters
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:01.004486+00:00
-- url     : https://prove2.me/theorems/c5c3a8b8-e94b-544f-ade6-2027c18418ee
-- title:
--   Sec. S8 — the asymptotic parameters satisfy every clustering condition, and $p_{th}\ge7\times10^{-40}$
-- statement:
--   For the parameters (S190)-(S191) with $f(k)=k\log k$:
--   1. $c=\sum_{n\ge2}n\log n/2^{n-1}$ satisfies $\sum_{j=0}^{k-2}f(k-j)2^j\le c\,2^{k-1}$ for every $k\ge1$ (S193)-(S195);
--   2. if $w_{\max},\beta,\gamma>0$, $\lambda>e$ and $\frac{12\gamma}\beta(\zeta(\log\lambda)-1)\le1$ (S196), then $\frac12\le\varphi_k\le1$ for every $k\ge1$ ($\varphi_k$ of (S123));
--   3. if moreover $\gamma>w_{\max}$, $\gamma\ge3\gamma/\lambda+4\beta+2w_{\max}\lambda^{-2\log2}$ and $\beta\lambda>4\gamma$ (S214)-(S216), then the conditions (S211) hold: (S47) for the edge parameters, $d^E_{k+1}\ge4b^E_k+3d^E_k$, (S124) $\varphi_k>2(d^E_k+w_{\max})/(b^E_k-w_{\max})>0$, and (S37), (S148) for the vertex parameters;
--   4. $\beta=72w_{\max}$, $\gamma=291w_{\max}$, $\lambda=320$ satisfy (S196) and (S214)-(S216) for every $w_{\max}>0$ (S217);
--   5. for $\xi,A>0$, $\Delta\ge0$, $0<w_{\min}\le w_{\max}$, $\Lambda=2/w_{\min}$, $\theta=w_{\max}/w_{\min}$: $p_{th}\ge1/(\xi A\lambda^{c\Delta}(1+2\theta(72+291))^\Delta)$ (S218)-(S220);
--   6. with $A=12\sqrt3\pi$, $\Delta=3$, $1\le\xi\le10$ and $\theta=2$: $p_{th}\ge7\times10^{-40}$ (S222).
--
--   Differences from the source:
--   - reading: p_th ≳ 7 × 10^{-40} (S222) → p_th ≥ 7 × 10^{-40} for every 1 ≤ ξ ≤ 10 at θ = 2; reason: the planner's and the drafter's numerical check give p_th ≥ 3.26 × 10^{-39} at ξ = 10 (and 7.06 × 10^{-40} for the weaker bound (S220)); "≳" is read as ≥
--   - generalization: (S211): b^E_k ≥ d^E_k > 0, d^E_{k+1} ≥ 4b^E_k + 3d^E_k, (S124) → additionally: monotonicity of both sequences (the standing (S37)/(S47)) and (S148) for the vertex parameters (S191); reason: all follow from (S212)-(S213) as the text derives them; these are the conditions the later lemmas use
--   - encoding: ζ(log λ), the Riemann zeta function → zetaR(s) = Σ_{n≥1} n^{-s} as a real series; reason: for λ > e the argument log λ exceeds 1, where the series converges to ζ
--   - reading: the parameter inequalities of (S196), (S214)-(S216) for general β, γ, λ → stated for all β > 0, γ > 0, λ > e and w_max > 0 in items 2-3; reason: the text derives items 2-3 for any parameters satisfying the constraints before fixing (S217)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Sec. S8 parameter verification (Eqs. (S193)-(S222)), p. 38

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Sec. S8 parameter verification (arXiv:2609.12262v1, Eqs. (S193)-(S222), pp. 37-39), for the
asymptotic parameters (S190) `b^E_k = βλ^{(k+1) log(k+1)} + w_max`, `d^E_k = γλ^{k log k} - w_max`
and (S191) `b^V_k = βλ^{(k+1) log(k+1)}`, `d^V_k = γλ^{k log k}`, `f(k) = k log k`:
1. `c = Σ_{n ≥ 2} n log n / 2^{n-1}` satisfies (S108): `Σ_{j=0}^{k-2} f(k-j) 2^j ≤ c 2^{k-1}`;
2. if `λ > e` and `(12γ/β)(ζ(log λ) - 1) ≤ 1` (S196), then `1/2 ≤ φ_k ≤ 1` for all `k ≥ 1`
   (`φ_k` of (S123) with (S190));
3. under (S196) and (S214)-(S216) (`γ > w_max`, `γ ≥ 3γ/λ + 4β + 2w_max λ^{-2 log 2}`, `βλ > 4γ`),
   the conditions (S211) of Lemmas S15, S22, S26 hold: (S47) for the edge and vertex parameters,
   `d^E_{k+1} ≥ 4b^E_k + 3d^E_k`, (S124) `φ_k > 2(d^E_k + w_max)/(b^E_k - w_max) > 0` and (S148);
4. `β = 72w_max`, `γ = 291w_max`, `λ = 320` satisfy (S196) and (S214)-(S216) simultaneously (S217);
5. then `p_th ≥ 1/(ξAλ^{cΔ}(1 + 2θ(β' + γ'))^Δ)`, `θ = w_max/w_min`, `β' = 72`, `γ' = 291`,
   `Λ = 2/w_min` (S218)-(S220);
6. with `A = 12√3π`, `Δ = 3`, `ξ ≤ 10` and `θ = 2`: `p_th ≥ 7 × 10^{-40}` (S222). -/
theorem claim_S8_parameters :
    (∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k - 1), fKlogK (k - j) * 2 ^ j ≤ cKlogK * 2 ^ (k - 1)) ∧
    (∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → 0 < γ → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      ∀ k : ℕ, 1 ≤ k →
        1 / 2 ≤ phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ∧
        phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ≤ 1) ∧
    (∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      wmax < γ → 3 * γ / lam + 4 * β + 2 * wmax * lam ^ (-2 * Real.log 2) ≤ γ → 4 * γ < β * lam →
        ScaleSeq (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        (∀ k : ℕ, 1 ≤ k →
          4 * bEasym β lam wmax k + 3 * dEasym γ lam wmax k ≤ dEasym γ lam wmax (k + 1)) ∧
        CondS22 wmax (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        ScaleSeq (dVasym γ lam) (bVasym β lam) ∧ CondS26 (dVasym γ lam) (bVasym β lam)) ∧
    (∀ wmax : ℝ, 0 < wmax →
      Real.exp 1 < 320 ∧
      12 * (291 * wmax) / (72 * wmax) * (zetaR (Real.log 320) - 1) ≤ 1 ∧
      wmax < 291 * wmax ∧
      3 * (291 * wmax) / 320 + 4 * (72 * wmax) + 2 * wmax * (320 : ℝ) ^ (-2 * Real.log 2) ≤
        291 * wmax ∧
      4 * (291 * wmax) < 72 * wmax * 320) ∧
    (∀ ξ A Δ wmin wmax : ℝ, 0 < ξ → 0 < A → 0 ≤ Δ → 0 < wmin → wmin ≤ wmax →
      1 / (ξ * A * (320 : ℝ) ^ (cKlogK * Δ) * (1 + 2 * (wmax / wmin) * (72 + 291)) ^ Δ) ≤
        pthS110 ξ A 320 cKlogK Δ (2 / wmin) (72 * wmax) (291 * wmax) wmax (fKlogK 1)) ∧
    (∀ ξ wmin : ℝ, 1 ≤ ξ → ξ ≤ 10 → 0 < wmin →
      (7 : ℝ) * 10 ^ (-40 : ℤ) ≤
        pthS110 ξ (12 * Real.sqrt 3 * Real.pi) 320 cKlogK 3 (2 / wmin) (72 * (2 * wmin))
          (291 * (2 * wmin)) (2 * wmin) (fKlogK 1)) := by sorry

end ParSparseBlossom
