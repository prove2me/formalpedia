-- Prove2me | Theorems.hex_c4.hex_d9.Thm_FluidGreedyMatching_CliqueBomb_fl_engine
-- name    : FluidGreedyMatching.CliqueBomb.fl_engine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:43.321195+00:00
-- url     : https://prove2.me/theorems/c4d99102-9873-47d8-afed-338df63ca5c7
-- title:
--   Second-moment fluid comparison for a finite Markov chain
-- statement:
--   Let $P$ be a Markov kernel on a finite set $\mathcal X$, started at $x_0$, and let $X_t$ be the chain after $t$ steps. Let $c:\mathcal X\to\mathbb R^k$ be a vector of observables and $(z_t)_{t\ge0}$ a deterministic sequence in $\mathbb R^k$. Write $\Phi_t(x)=\sum_j (c_j(x)-z_{t,j})^2$. Assume a set of good states containing $x_0$ and closed under transitions, constants $a,b\ge0$, $\beta$, $R>0$ and a horizon $T$, such that for all $t<T$ and good $x$:
--
--   1. (bounded jumps) for every $y$ with $P(x,y)>0$ and every $i$, $|c_i(y)-c_i(x)-(z_{t+1,i}-z_{t,i})|\le\beta$;
--   2. (drift inside the tube) if $\Phi_t(x)\le R$ then for every $i$,
--   $$\Big|\mathbb E[c_i(X_{t+1})\mid X_t=x]-c_i(x)-(z_{t+1,i}-z_{t,i})\Big|\le a\sqrt{\Phi_t(x)}+b.$$
--
--   Then
--   $$\Pr\big(\Phi_T(X_T)>R\big)\le \frac{(1+2ka+kb)^T\,\big(\Phi_0(x_0)+T(kb+k\beta^2)\big)}{R}.$$
--
--   This is the probabilistic engine of the fluid-limit argument: with $a=O(1/n)$, $b=O(1/n)$, $T=O(n)$ and $R=(\delta n)^2$ the exit probability from a tube of width $\delta n$ around the deterministic trajectory is $O(1/n)$. No regularity outside the tube is needed.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, proof of Lemma 3.1 (p. 12) — a second-moment replacement for Theorem 2.1 (p. 7)

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_engine {α : Type} [Fintype α] (step : α → PMF α) (x₀ : α) {k : ℕ}
    (c : α → Fin k → ℝ) (z : ℕ → Fin k → ℝ) (Good : α → Prop)
    (hgood0 : Good x₀) (hgood : ∀ x y, Good x → step x y ≠ 0 → Good y)
    (a b β R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) (T : ℕ)
    (hjump : ∀ t < T, ∀ x y, Good x → step x y ≠ 0 →
      ∀ i, |c y i - c x i - (z (t + 1) i - z t i)| ≤ β)
    (hdrift : ∀ t < T, ∀ x, Good x → ∑ j, (c x j - z t j) ^ 2 ≤ R →
      ∀ i, |pexp (step x) (fun y => c y i) - c x i - (z (t + 1) i - z t i)| ≤
        a * Real.sqrt (∑ j, (c x j - z t j) ^ 2) + b) :
    pexp (iterLaw step x₀ T) (fun x => if R < ∑ j, (c x j - z T j) ^ 2 then 1 else 0) ≤
      (1 + 2 * k * a + k * b) ^ T *
        (∑ j, (c x₀ j - z 0 j) ^ 2 + T * (k * b + k * β ^ 2)) / R := by sorry

end FluidGreedyMatching.CliqueBomb
