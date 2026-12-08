-- Prove2me | Theorems.hex_93.hex_d8.Thm_CVShadowTomo_lemma_13
-- name    : CVShadowTomo.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:09.130477+00:00
-- url     : https://prove2.me/theorems/93d8fccd-46c5-5e08-819f-5b4c6f9247dd
-- title:
--   Lemma 13 — $f_{\mu,T}\in L^1\cap L^2$, $\int|f_{\mu,T}|=(2\pi)^m$, $\int f_{\mu,T}^2\le\pi^m$, $\tilde f_{\mu,T}=f_{\mu,T}$
-- statement:
--   For every probability measure $\mu$ on the symplectic group $\mathrm{Sp}(2m)$ and every symplectic $T$, the function $f_{\mu,T}(x)=\int d\mu(S)e^{-\frac12\|TSx\|^2}$ of (55) is in $L^1(\mathbb R^{2m})\cap L^2(\mathbb R^{2m})$, with
--   $$\int d^{2m}x\,|f_{\mu,T}(x)|=(2\pi)^m,\qquad\int d^{2m}x\,f_{\mu,T}^2(x)\le\pi^m\quad(128),$$
--   and $\tilde f_{\mu,T}=f_{\mu,T}$, where $\tilde f_{\mu,T}(x)=\int\frac{d^{2m}u}{(2\pi)^m}f_{\mu,T}(u)e^{ix^\intercal\Omega u}$ (62).
--
--   Differences from the source:
--   - reading: “for every measure μ on the symplectic group” → every probability measure μ on Sp(2m) (`IsSympProb μ`); reason: the lemma is about “the function f_{μ,T} defined in (55)”, and (55) is defined for the protocol’s “probability distribution μ” on Sp(2m) (p. 8); the proof uses μ(Sp(2m)) = 1. Read literally for an arbitrary measure the identity would fail (mass c gives c(2π)^m), so “every measure” is read as every probability measure of the protocol
--   - encoding: f_{μ,T} ∈ L¹(ℝ^{2m}) ∩ L²(ℝ^{2m}) → `Integrable (fMu μ T)` and `MemLp (fMu μ T) 2` for Lebesgue measure on ℝ^{2m}; reason: the same function spaces
--   - encoding: a measure on the symplectic group → a measure on real 2m × 2m matrices carried by the symplectic matrices; reason: Sp(2m) is a closed subset of the matrices; the same measures
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Lemma 13, p. 26

import Mathlib
import Definitions.hex_2d.hex_91.Def_CVShadowTomo_Protocol

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

/-- Lemma 13 (arXiv:2211.07578v2, p. 26). For every probability measure `μ` on the symplectic
group and every symplectic `T`, the function `f_{μ,T}(x) = ∫ dμ(S) e^{−½‖TSx‖²}` (55) is in
`L¹(ℝ^{2m}) ∩ L²(ℝ^{2m})`; more precisely `∫ d^{2m}x |f_{μ,T}(x)| = (2π)^m` and
`∫ d^{2m}x f_{μ,T}(x)² ≤ π^m` (128). Moreover `f̃_{μ,T} = f_{μ,T}`, where
`f̃_{μ,T}(x) = ∫ d^{2m}u/(2π)^m f_{μ,T}(u) e^{i x^⊺Ωu}` (62). -/
theorem lemma_13 {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι))
    (hμ : IsSympProb μ) (T : PMat ι) (hT : IsSymplectic T) :
    Integrable (fMu μ T) ∧ MemLp (fMu μ T) 2 ∧
      ∫ x, |fMu μ T x| = (2 * Real.pi) ^ Fintype.card ι ∧
      ∫ x, fMu μ T x ^ 2 ≤ Real.pi ^ Fintype.card ι ∧
      ∀ x : Phase ι, (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
          ∫ u, (fMu μ T u : ℂ) * Complex.exp (Complex.I * (symp x u : ℂ)) = (fMu μ T x : ℂ) := by sorry

end CVShadowTomo
