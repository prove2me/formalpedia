-- Prove2me | Theorems.hex_98.hex_25.Thm_FoundationsML_ModelSelection_srm_finite_classes_factor_three_oracle
-- name    : FoundationsML.ModelSelection.srm_finite_classes_factor_three_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:06.408876+00:00
-- url     : https://prove2.me/theorems/9825e693-719b-512b-b5ca-168783862ce0
-- title:
--   Fast-rate SRM for finite classes: $R(h_{\mathrm{SRM}})\le3R(h)+\frac6m\log\frac{\pi^2k^2|H_k|}{3\delta}$
-- statement:
--   A fast-rate version of the SRM learning guarantee (Theorem 4.2) for a countable family of finite hypothesis sets, in which the square-root penalties are replaced by logarithmic ones at the price of a multiplicative constant $3$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. For each $k\ge1$ let $H_k=\{g_{k,0},\dots,g_{k,N_k-1}\}$ be a finite hypothesis set of size $N_k$, each hypothesis having a measurable disagreement set with $c$. Fix $\delta>0$ and a sample size $m\ge1$, and define the penalty
--   $$\mathrm{pen}(k)=\frac1m\log\frac{\pi^2k^2N_k}{3\delta}.$$
--   Let $h_{\mathrm{SRM}}(S)$ be a structural risk minimizer for this penalty, as in (4.4): it belongs to $H_{k_{\mathrm{sel}}(S)}$ for some $k_{\mathrm{sel}}(S)\ge1$, and
--   $$\widehat R_S(h_{\mathrm{SRM}})+\mathrm{pen}(k_{\mathrm{sel}})\le\widehat R_S(h)+\mathrm{pen}(k)\quad\text{for all }k\ge1,\ h\in H_k .$$
--   Then, with probability at least $1-\delta$ over $S\sim D^m$, for all $k\ge1$ and $h\in H_k$,
--   $$R(h_{\mathrm{SRM}})\le3\,R(h)+\frac6m\log\frac{\pi^2k^2N_k}{3\delta}.$$
--
--   Theorem 4.2 gives $R(h_{\mathrm{SRM}})\le\inf_h\big(R(h)+2\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}\big)+\sqrt{2\log(3/\delta)/m}$. For finite classes, the analogue obtained here has deviation terms of order $\log(k\,N_k/\delta)/m$ rather than square roots. It therefore gives a much faster rate whenever some $h\in H_k$ has small error. The structure of the argument is the book's: a weighted union bound over $k$ with weights proportional to $1/k^2$, followed by a comparison of the SRM objective at $h_{\mathrm{SRM}}$ and at $h$.
--
--   **Formalization Note.** Hypothesis sets are indexed as `g k : Fin (N k) → X → Y`. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and Theorem 4.2 with its union-bound proof, pp. 65-66; exponential-moment (Chernoff) bounds of Appendix D for finite hypothesis sets

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate ("factor-three") SRM learning guarantee for a countable union of finite hypothesis
sets (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3,
SRM objective (4.4) and Theorem 4.2, pp. 65-66): if `h_SRM` minimizes
`R̂_S(h) + log(π² k² |H_k| / (3δ))/m` over `k ≥ 1, h ∈ H_k`, then with probability at least `1 − δ`,
`R(h_SRM) ≤ 3 R(h) + 6 log(π² k² |H_k| / (3δ))/m` for all `k ≥ 1` and `h ∈ H_k`. -/
theorem srm_finite_classes_factor_three_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (N : ℕ → ℕ) (g : (k : ℕ) → Fin (N k) → X → Y)
    (hA : ∀ k j, MeasurableSet {x | g k j x ≠ c x}) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ0 : 0 < δ)
    (ksel : (Fin m → X) → ℕ) (hsel : (Fin m → X) → X → Y) (hk1 : ∀ S, 1 ≤ ksel S)
    (hmem : ∀ S, ∃ j, hsel S = g (ksel S) j)
    (hopt : ∀ S k (j : Fin (N k)), 1 ≤ k →
      EmpiricalError S c (hsel S) +
          Real.log (Real.pi ^ 2 * (ksel S : ℝ) ^ 2 * N (ksel S) / (3 * δ)) / m ≤
        EmpiricalError S c (g k j) + Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) / m) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N k), GeneralizationError D c (hsel S) ≤
          3 * GeneralizationError D c (g k j) +
            6 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) / m}).toReal := by sorry

end FoundationsML.ModelSelection
