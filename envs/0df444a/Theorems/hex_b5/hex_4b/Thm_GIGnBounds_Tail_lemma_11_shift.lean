-- Prove2me | Theorems.hex_b5.hex_4b.Thm_GIGnBounds_Tail_lemma_11_shift
-- name    : GIGnBounds.Tail.lemma_11_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:56.584766+00:00
-- url     : https://prove2.me/theorems/b54b7118-938d-5fd6-b2d4-d61e5b20bd11
-- title:
--   Lemma 11 (variant) — all-time supremum with drift from integer-point and short-interval control, for $x\ge 2Z$
-- statement:
--   This is a variant of Lemma 11 of Li–Goldberg, which converts control of a centred process over integer points and over short intervals into a tail bound for its all-time supremum with negative linear drift.
--
--   Let $\{\varphi(t),t\ge0\}$ be a real-valued stochastic process with $\varphi(0)=0$ almost surely. Suppose there are constants $H_1,H_2>0$, $1<s<r_1$, $r_2>2$ and $Z\ge0$ such that:
--
--   1. for all integers $m\ge1$ and all $x\ge Z$, $x>0$,
--   $$\mathbb P\Big(\max_{j\in\{0,\dots,m\}}\varphi(j)\ge x\Big)\le H_1m^{s}x^{-r_1};$$
--   2. for all integers $j\ge0$, all $t_0\in(0,1]$ and all $x\ge Z$, $x>0$,
--   $$\mathbb P\Big(\sup_{0\le u\le t_0}\big(\varphi(j+u)-\varphi(j)\big)\ge x\Big)\le H_2t_0^{r_2/2}x^{-r_2}.$$
--
--   Then for every drift $\nu>0$ and every $x\ge 2Z$ with $x>0$,
--   $$\mathbb P\Big(\sup_{t\ge0}\big(\varphi(t)-\nu t\big)\ge x\Big)\le 12\Big(1+\frac1{r_1-s}\Big)\Big(H_1\,4^{r_1}x^{-(r_1-s)}\nu^{-s}+H_2\,4^{r_2}(x\nu)^{-r_2/2}\Big).$$
--
--   **Relation to the paper.** The paper's Lemma 11 assumes that $\varphi$ has stationary increments, assumes condition 2 only for $j=0$, and concludes for $x\ge4Z$. Stationary increments together with condition 2 at $j=0$ imply condition 2 for every integer shift $j$, so the hypotheses here are implied by the paper's; the conclusion, with the paper's constant, holds on the larger range $x\ge2Z$. The larger range is what Lemma 4 needs: there $Z=4$ (from Lemma 13) while Lemma 4 is stated for $x\ge8$.
--
--   In the paper the lemma is applied to $\varphi(t)=nt-\sum_{i=1}^nN_{e,i}(t)$ with drift $\frac12(n-\mu_A)$, giving the bound on the service supremum (6).
--
--   **Formalization Note** The process is a function $\varphi:\Omega\to\mathbb R\to\mathbb R$; probabilities are `P.real` of the corresponding sets, so no measurability hypothesis is needed. The suprema are the extended-real suprema `supUpTo` and `supFrom` of the mission's setting file, and the maximum over $\{0,\dots,m\}$ is written as an existential.
-- source:
--   Y. Li and D. A. Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, https://arxiv.org/abs/1706.04628v3, §7.2.1, p. 34, Lemma 11 (proof in supplemental appendix §8.10, pp. 62–66); variant with integer-shift hypothesis and threshold x ≥ 2Z

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory

namespace GIGnBounds.Tail

theorem lemma_11_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ → ℝ) (hφ0 : ∀ᵐ ω ∂P, φ ω 0 = 0) (H₁ H₂ s r₁ r₂ Z : ℝ) (hH₁ : 0 < H₁)
    (hH₂ : 0 < H₂) (hs : 1 < s) (hr₁ : s < r₁) (hr₂ : 2 < r₂) (hZ : 0 ≤ Z)
    (hi : ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | ∃ j ∈ Finset.range (m + 1), x ≤ φ ω j} ≤ H₁ * (m : ℝ) ^ s * x ^ (-r₁))
    (hii : ∀ j : ℕ, ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ x : ℝ, Z ≤ x → 0 < x →
      P.real {ω | (x : EReal) ≤ supUpTo (fun u => φ ω (j + u) - φ ω j) t₀} ≤
        H₂ * t₀ ^ (r₂ / 2) * x ^ (-r₂))
    (ν : ℝ) (hν : 0 < ν) (x : ℝ) (hx : 2 * Z ≤ x) (hx0 : 0 < x) :
    P.real {ω | (x : EReal) ≤ supFrom (fun t => φ ω t - ν * t)} ≤
      12 * (1 + 1 / (r₁ - s)) * (H₁ * 4 ^ r₁ * x ^ (-(r₁ - s)) * ν ^ (-s) +
        H₂ * 4 ^ r₂ * (x * ν) ^ (-(r₂ / 2))) := by sorry

end GIGnBounds.Tail
