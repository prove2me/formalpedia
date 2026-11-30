-- Prove2me | Theorems.hex_8d.hex_ea.Thm_HitRunGaps_Spectral_KV_hitRun_gap_of_cert
-- name    : HitRunGaps.Spectral.KV.hitRun_gap_of_cert
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:15.255864+00:00
-- url     : https://prove2.me/theorems/8dea2e55-290f-5ca5-83f6-268a4b58c82b
-- title:
--   Hit-and-Run gap from dual certificates: $\lambda_{HR}\ge 1/(6AB)$
-- statement:
--   Let $n\ge1$ and let $K\subset\mathbb R^n$ be bounded, open, convex and nonempty. Suppose $A,B>0$ and every centered $f\in L^2(K)$ admits a matrix field $U$ in the $L^2$-closure of Jacobians of $C_c^\infty(K;\mathbb R^n)$ with
--   $$\|f\|_2^2\le A\langle f,\operatorname{tr}U\rangle,\quad \|U\|_F^2\le B\langle f,\operatorname{tr}U\rangle,\quad\|\operatorname{tr}U\|_2^2\le\|U\|_F^2$$
--   (`CertBound K A B`). Then the spectral gap of Hit-and-Run (uniform direction on the sphere, uniform point on the chord) satisfies
--   $$\lambda_{HR}\ge\frac{1}{6AB}.$$
--
--   The proof uses the dual certificates $g_\theta=n\,\theta^{\mathsf T}U\theta$: chord averages of $g_\theta$ vanish, $\int g_\theta\,d\sigma(\theta)=\operatorname{tr}U$, and the fourth moments of the uniform sphere law control $\int\|g_\theta\|^2d\sigma$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Proposition 2.1 and its proof (pp. 7–8), dual-certificate argument of §1.2.2.

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem hitRun_gap_of_cert {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hcert : CertBound K A B) :
    ENNReal.ofReal (1 / (6 * A * B)) ≤ hitRunGap K := by sorry

end HitRunGaps.Spectral.KV
