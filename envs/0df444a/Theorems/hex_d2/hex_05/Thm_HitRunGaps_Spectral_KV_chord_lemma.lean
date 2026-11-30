-- Prove2me | Theorems.hex_d2.hex_05.Thm_HitRunGaps_Spectral_KV_chord_lemma
-- name    : HitRunGaps.Spectral.KV.chord_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.300509+00:00
-- url     : https://prove2.me/theorems/d2052e21-926d-517f-9782-675af0a0c3ce
-- title:
--   Chord inequality: $\langle f,\partial_\theta\varphi\rangle_\pi^2\le 2\,\mathcal E_\theta(f)\,\|\partial_\theta\varphi\|_\pi^2$
-- statement:
--   Let $K\subset\mathbb R^n$ be bounded, open, convex and nonempty with uniform probability $\pi$, let $\theta$ be a unit vector, let $P_\theta(x,\cdot)$ be the uniform law on the chord $K\cap(x+\mathbb R\theta)$, and let
--   $$\mathcal E_\theta(f)=\tfrac12\int\!\!\int (f(x)-f(y))^2\,P_\theta(x,dy)\,\pi(dx)$$
--   be the chord Dirichlet form (`chordForm K θ f`). For every measurable $f\in L^2(\pi)$ and every smooth $\varphi$ compactly supported in $K$,
--   $$\Big(\int f\,\partial_\theta\varphi\,d\pi\Big)^2\le 2\,\mathcal E_\theta(f)\int(\partial_\theta\varphi)^2\,d\pi .$$
--
--   The chord average of $\partial_\theta\varphi$ vanishes by the fundamental theorem of calculus, and the reversibility of the chord kernel then lets one replace $f(x)$ by $f(x)-f(y)$ before applying Cauchy–Schwarz.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), proof of Proposition 2.1 (p. 8): $P_	heta g_	heta=0$ by the fundamental theorem of calculus on chords, and (2.3).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem chord_lemma {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {θ : Space n} (hθ : ‖θ‖ = 1) (f : Space n → ℝ) (hfm : Measurable f)
    (hf : MemLp f 2 (uniform K)) (φ : Space n → ℝ)
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2) ≤
      2 * chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by sorry

end HitRunGaps.Spectral.KV
