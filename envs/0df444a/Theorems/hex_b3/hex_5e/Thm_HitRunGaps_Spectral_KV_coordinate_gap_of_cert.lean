-- Prove2me | Theorems.hex_b3.hex_5e.Thm_HitRunGaps_Spectral_KV_coordinate_gap_of_cert
-- name    : HitRunGaps.Spectral.KV.coordinate_gap_of_cert
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:36.39254+00:00
-- url     : https://prove2.me/theorems/b35e2dd8-6640-5719-80e5-7f0114169606
-- title:
--   Coordinate Hit-and-Run gap from dual certificates: $\lambda_{CHAR}\ge 1/(2nAB)$
-- statement:
--   Let $n\ge1$, let $K\subset\mathbb R^n$ be bounded, open, convex and nonempty, let $b_1,\dots,b_n$ be an orthonormal basis, and suppose `CertBound K A B` holds with $A,B>0$ (see the definition file). Then the spectral gap of Coordinate Hit-and-Run along the basis $b$ satisfies
--   $$\lambda_{CHAR}\ge\frac{1}{2nAB}.$$
--
--   The certificates are $g_i=b_i^{\mathsf T}Ub_i$, whose chord averages along $b_i$ vanish and which sum to $\operatorname{tr}U$.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Proposition 2.2 and its proof (pp. 8–9), §1.2.2.

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem coordinate_gap_of_cert {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hcert : CertBound K A B)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    ENNReal.ofReal (1 / (2 * n * A * B)) ≤ coordinateGap K b := by sorry

end HitRunGaps.Spectral.KV
