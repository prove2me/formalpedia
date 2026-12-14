-- Prove2me | Theorems.hex_c2.hex_c2.Thm_FasterRandDD_proposition_S3
-- name    : FasterRandDD.proposition_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:47.764935+00:00
-- url     : https://prove2.me/theorems/c2c2a8b1-c21c-56ad-a54a-02283e7fceae
-- title:
--   Proposition S3 (corrected: the value (S81) for f_Z) — CDD sign functions satisfy the K-th order integral condition; maxima of their K-fold integrals
-- statement:
--   Let $K\ge1$, $\tau\ge0$, $T=4^K\tau$, and $f_\alpha(t)=\prod_{k=0}^{K-1}\alpha_{\ell_k}$ for $\lfloor t/\tau\rfloor=\ell=\sum_k\ell_k4^k$, with $x=(1,1,-1,-1)$, $y=(1,-1,1,-1)$, $z=(1,-1,-1,1)$; let $F^{(k)}_\alpha(t)=\int_0^tdt_1\int_0^{t_1}dt_2\cdots\int_0^{t_{k-1}}dt_k f_\alpha(t_k)$. Then
--   - (S79) $F^{(k)}_\alpha(T)=0$ for all $1\le k\le K$ and $\alpha\in\{X,Y,Z\}$;
--   - (S80) $\max_{t\in[0,T]}|F^{(K)}_X(t)|=2^{K(K-1)+1}\tau^K$;
--   - (S81, corrected) $\max_{t\in[0,T]}|F^{(K)}_Z(t)|=2^{(K-1)(K-2)/2}\tau^K$;
--   - (S82) $\max_{t\in[0,T]}|F^{(K)}_Y(t)|=2^{(K-1)^2}\tau^K$;
--   each maximum attained on $[0,T]$.
--
--   Differences from the source:
--   - correction: (S81): max_t |F^{(K)}_Z(t)| = 2^{(2K−1)(K−1)} τ^{2K} → max_{t∈[0,T]} |F^{(K)}_Z(t)| = 2^{(K−1)(K−2)/2} τ^K; reason: the printed value is the paper's (S103) with K → 2K, i.e. the 2K-fold integral (f_Z is the binary-digit sign of (S90) with 2K digits), and has the wrong dimension τ^{2K}; counterexample K = 1, τ = 1/2: max |∫₀ᵗ f_Z| = τ = 1/2 > 1/4 = printed value; the K-fold maximum 2^{(K−1)(K−2)/2}τ^K is (S103) itself (the K-fold integral of f_Z restricted to [0,2^Kτ] is (S90)'s F and the rest of [0,T] repeats it up to sign); numerically exact for K = 1..4 (1, 1, 2, 8); no case is excluded
--   - encoding: max_t |…| = value → IsGreatest of {|F^{(K)}_α(t)| : t ∈ [0,T]} at the value; reason: a maximum is an attained greatest element; no real sup default
--   - encoding: f_α on [0,T] (value at t = T unspecified) → f_α(T) = 1 (ℓ = 4^K has K zero low digits); reason: a single point does not change any integral
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Proposition S3, SM pp. 9-10 (PDF pp. 16-17)

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

/-!
Proposition S3 (corrected: the value (S81) of the K-fold integral of `f_Z`) — Yi, Kim, Marvian,
*Faster Randomized Dynamical Decoupling*, arXiv:2409.18369v2, SM pp. 9–10, Eqs. (S76)–(S82)
(PDF pp. 16–17).

`K ≥ 1`, `τ ≥ 0`, `T = 4^K τ`; `f_α(t) = Π_{k=0}^{K-1} α_{ℓ_k}` for `⌊t/τ⌋ = ℓ = Σ_k ℓ_k 4^k`
with `x = (1,1,-1,-1)`, `y = (1,-1,1,-1)`, `z = (1,-1,-1,1)`; `F^{(k)}_α = iterInt f_α k` is the
`k`-fold iterated integral `∫₀ᵗ dt₁ ⋯ ∫₀^{t_{k-1}} dt_k f_α(t_k)`.
(S79): `F^{(k)}_α(T) = 0` for `1 ≤ k ≤ K` and `α ∈ {X, Y, Z}` (the K-th order integral
condition). The maxima over `t ∈ [0, T]` of `|F^{(K)}_α(t)|` (attained) are
`2^{K(K-1)+1} τ^K` for X (S80), `2^{(K-1)(K-2)/2} τ^K` for Z (S81, corrected) and
`2^{(K-1)²} τ^K` for Y (S82).
-/

namespace FasterRandDD

theorem proposition_S3 (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let T : ℝ := 4 ^ K * τ
    (IntegralCondition (cddSign signX K τ) T K ∧ IntegralCondition (cddSign signY K τ) T K ∧
        IntegralCondition (cddSign signZ K τ) T K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signX K τ) K t|) '' Set.Icc 0 T)
        (2 ^ (K * (K - 1) + 1) * τ ^ K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signZ K τ) K t|) '' Set.Icc 0 T)
        (2 ^ ((K - 1) * (K - 2) / 2) * τ ^ K) ∧
      IsGreatest ((fun t => |iterInt (cddSign signY K τ) K t|) '' Set.Icc 0 T)
        (2 ^ ((K - 1) ^ 2) * τ ^ K) := by sorry
