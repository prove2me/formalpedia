-- Prove2me | Theorems.hex_d8.hex_3f.Thm_HitRunGaps_Spectral_KV_cert_of_geometry
-- name    : HitRunGaps.Spectral.KV.cert_of_geometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.300427+00:00
-- url     : https://prove2.me/theorems/d83f2d65-2e4e-5afc-b506-a464e7be908f
-- title:
--   Dual certificates on convex bodies: `CertBound K (1+M) 1` with $M=4(128D^2+32n^2P)/r^2$
-- statement:
--   Let $n\ge1$ and $K\subset\mathbb R^n$ bounded, open and convex with $B(c,r)\subseteq K\subseteq\bar B(c,D)$, $r>0$, and $C_{PI}(K)\le P$ with $P\ge0$. Then `CertBound K (1+M) 1` holds with
--   $$M=\frac{4\,(128D^2+32n^2P)}{r^2}:$$
--   every centered $f\in L^2(K)$ admits $U$ in the closure of test Jacobians with $\langle f,\operatorname{tr}U\rangle=\|U\|_F^2$, $\|\operatorname{tr}U\|^2\le\|U\|_F^2$ and $\|f\|_2^2\le(1+M)\|U\|_F^2$.
--
--   This is the Babuška–Aziz bound $C_{BA}\le1+4C_{IPI}$ of Theorem 1.4 combined with the improved Poincaré bound $C_{IPI}\lesssim(D^2+n^2C_{PI})/r^2$, in dual (certificate) form: $U$ is the Riesz representative of $v\mapsto\langle f,\operatorname{div}v\rangle$ from Lemma B.2.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Theorem 1.4 and its proof (pp. 14–16, Lemmas B.2–B.5) combined with Theorem 3.1/Corollary 3.2 (pp. 9–10).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem cert_of_geometry {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P) :
    CertBound K (1 + 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2) 1 := by sorry

end HitRunGaps.Spectral.KV
