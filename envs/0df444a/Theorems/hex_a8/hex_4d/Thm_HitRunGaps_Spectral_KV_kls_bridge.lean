-- Prove2me | Theorems.hex_a8.hex_4d.Thm_HitRunGaps_Spectral_KV_kls_bridge
-- name    : HitRunGaps.Spectral.KV.kls_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:14.872514+00:00
-- url     : https://prove2.me/theorems/a84db5d8-cd4a-541d-b41b-952e24e9ec43
-- title:
--   KLS bound for the domain Sobolev Poincaré constant: $C_{PI}(K)\lesssim\|\mathrm{Cov}\,\pi_K\|_{op}$
-- statement:
--   There is a universal constant $C>0$ such that for every $n\ge1$ and every bounded, open, nonempty convex set $K\subset\mathbb R^n$ with uniform probability measure $\pi_K$,
--   $$C_{PI}(K)\le C\,\|\mathrm{Cov}(\pi_K)\|_{op},$$
--   where $C_{PI}(K)$ is the least constant with $\operatorname{Var}f\le C_{PI}(K)\int_K|\nabla f|^2$ for all $f$ in the Sobolev space $H^1(K)$ (weak derivatives, unnormalized Lebesgue measure; the normalization cancels).
--
--   This transfers the KLS bound $C_P(\mu)\lesssim\|\mathrm{Cov}\,\mu\|_{op}$, proved on the platform for log-concave laws with the local-slope (Lipschitz) convention, to the domain $H^1$ convention used in the mission: the uniform law on a convex body is log-concave (Brunn–Minkowski), and $H^1(K)$ functions are approximated by mollification on inner homothetic copies of $K$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), proof of Theorem 1.1 (p. 7), citing [BKL26, SZ26] (KLS conjecture, Bizeul–Klartag–Lehec arXiv:2610.05474 Thm 1.1).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem kls_bridge : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ K : Set (Space n),
    IsOpen K → Bornology.IsBounded K → Convex ℝ K → K.Nonempty →
    poincare K ≤ ENNReal.ofReal C * covarianceNorm K := by sorry

end HitRunGaps.Spectral.KV
