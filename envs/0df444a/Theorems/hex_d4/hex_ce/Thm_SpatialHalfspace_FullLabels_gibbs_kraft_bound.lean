-- Prove2me | Theorems.hex_d4.hex_ce.Thm_SpatialHalfspace_FullLabels_gibbs_kraft_bound
-- name    : SpatialHalfspace.FullLabels.gibbs_kraft_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:43.683048+00:00
-- url     : https://prove2.me/theorems/d4ce0767-45ea-5458-901c-e63ba30eb389
-- title:
--   Kraft–Fano bound for a discrete observation
-- statement:
--   This is the combination of the entropy bound for prefix-free codes with a Fano-type bound for approximate recovery (Lemmas 2.6 and 4.1 of the source), specialised to a discrete observation.
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space, $\iota$ a finite index set with $k=|\iota|$, and $\Psi:\Omega\to\{0,1\}^{\iota}$ a random bit vector with
--   $$P(\Psi=\psi)\le 2^{-k}\qquad\text{for every }\psi\in\{0,1\}^\iota .$$
--   Let $T$ be a random variable with values in a countable set $\mathcal T$, and let $\mathrm{len}:\mathcal T\to\mathbb N\cup\{\infty\}$ be a length function. Suppose $T\in C$ almost surely, where every $c\in C$ has finite length and $C$ satisfies Kraft's inequality
--   $$\sum_{c\in C}2^{-\mathrm{len}(c)}\le 1 .$$
--   Let $g:\mathcal T\to\{0,1\}^\iota$ be any decoder, $r\ge 0$ an integer, and $B\ge1$ a number such that every Hamming ball of radius $r$ in $\{0,1\}^\iota$ has at most $B$ points. Then
--   $$\mathbb E[\mathrm{len}(T)]+1\;\ge\;\bigl(k-\log_2 B\bigr)\cdot P\bigl(d_H(\Psi,g(T))\le r\bigr).$$
--
--   This is the inequality $C_W\ge I(\Psi;T\mid S)\ge \gamma k(1-h_2(r/k))-1$ used in the proofs of Theorem 4.3 and Lemma D.2, stated for a fixed value of the conditioning variable; with $B=2^{k h_2(r/k)}$ it recovers the source's bound.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral in $[0,\infty]$; the left-hand side is `ENNReal.ofReal` of the real product, so it is $0$ when $k-\log_2B<0$.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, pp. 6-7 and 14-15, Lemma 2.6 and Lemma 4.1 (proof in App. A.4)

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

/-- Kraft–Fano bound for a discrete observation. Let `Ψ` be a random bit vector indexed by a
finite set `ι` with `P(Ψ = ψ) ≤ 2^{-|ι|}` for all `ψ`, and let `T` be a countably-valued
observation that almost surely lies in a set `C` of finite-length codewords obeying Kraft's
inequality `∑_{c ∈ C} 2^{-len c} ≤ 1`. For every decoder `g` and radius `r`, if every Hamming ball
of radius `r` has at most `B ≥ 1` points, then
`E[len T] + 1 ≥ (|ι| − log₂ B) · Pr[d_H(Ψ, g(T)) ≤ r]`. -/
theorem gibbs_kraft_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Type*} [Countable τ] [MeasurableSpace τ]
    [MeasurableSingletonClass τ]
    (Ψ : Ω → (ι → Bool)) (T : Ω → τ) (hΨ : Measurable Ψ) (hT : Measurable T)
    (hunif : ∀ ψ, P (Ψ ⁻¹' {ψ}) ≤ ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹)
    (len : τ → ℕ∞) (C : Set τ) (hfin : ∀ c ∈ C, len c ≠ ⊤)
    (hkraft : ∑' c : C, (2⁻¹ : ℝ≥0∞) ^ (len c).toNat ≤ 1)
    (hTC : ∀ᵐ ω ∂P, T ω ∈ C)
    (g : τ → (ι → Bool)) (r : ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ c : ι → Bool, ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ c ≤ r).card : ℝ) ≤ B) :
    ENNReal.ofReal (((Fintype.card ι : ℝ) - Real.logb 2 B) *
        (P {ω | hammingDist (Ψ ω) (g (T ω)) ≤ r}).toReal) ≤
      ∫⁻ ω, (len (T ω) : ℝ≥0∞) ∂P + 1 := by sorry

end SpatialHalfspace.FullLabels
