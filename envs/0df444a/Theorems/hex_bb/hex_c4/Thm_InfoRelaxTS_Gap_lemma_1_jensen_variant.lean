-- Prove2me | Theorems.hex_bb.hex_c4.Thm_InfoRelaxTS_Gap_lemma_1_jensen_variant
-- name    : InfoRelaxTS.Gap.lemma_1_jensen_variant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:13.208331+00:00
-- url     : https://prove2.me/theorems/bbc4c0de-36a1-5b79-80cc-867a223d0ed4
-- title:
--   Lemma 1: a variant of Jensen's inequality, $\mathbb E\max\{X+\varphi(X),0\}\ge\mathbb E\max\{\mathbb EX+\varphi(X),0\}$
-- statement:
--   This is Lemma 1 (a variant of Jensen's inequality, eq. (125)) of Min, Maglaras and Moallemi.
--
--   Let $\varphi:\mathbb R\to\mathbb R$ be nondecreasing, and let $X$ be an integrable real random variable with mean $\mu=\mathbb E[X]$. If $\max\{X+\varphi(X),0\}$ is integrable, then
--   $$
--   \mathbb E\big[\max\{X+\varphi(X),\,0\}\big]\;\ge\;\mathbb E\big[\max\{\mu+\varphi(X),\,0\}\big].
--   $$
--
--   Jensen's inequality alone would allow replacing $X$ by $\mu$ only if $X$ appeared in a single convex slot. Here $X$ also enters through $\varphi(X)$, and only the first occurrence is averaged. Monotonicity of $\varphi$ makes this one-slot averaging still decrease the expectation. Through its conditional versions (Corollaries 1–2 of the paper), this is the device behind the ordering $W^{\mathrm{IRS.FH}}\ge W^{\mathrm{IRS.V\text{-}Zero}}$ of the performance bounds (Theorem 2): a pull valued at a later posterior mean is replaced by an earlier one.
--
--   **Formalization Note** The statement is for a probability measure $P$ on an arbitrary measurable space. Integrability of $\max\{X+\varphi(X),0\}$ is assumed so that the left-hand Bochner integral is the true expectation; the right-hand integrand is then integrable automatically.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.3.2, Lemma 1, eq. (125) (proof (126)-(132)), pp. 56-57

import Mathlib

open MeasureTheory

namespace InfoRelaxTS.Gap

theorem lemma_1_jensen_variant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → ℝ) (hφ : Monotone φ)
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω)) 0) P) :
    ∫ ω, max ((∫ ω', X ω' ∂P) + φ (X ω)) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω)) 0 ∂P := by sorry

end InfoRelaxTS.Gap
