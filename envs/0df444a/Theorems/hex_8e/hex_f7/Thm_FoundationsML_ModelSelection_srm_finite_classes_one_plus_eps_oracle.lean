-- Prove2me | Theorems.hex_8e.hex_f7.Thm_FoundationsML_ModelSelection_srm_finite_classes_one_plus_eps_oracle
-- name    : FoundationsML.ModelSelection.srm_finite_classes_one_plus_eps_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:01:55.222142+00:00
-- url     : https://prove2.me/theorems/8ef76f85-f6da-4550-9e67-0da9bde5fbe2
-- title:
--   Fast-rate SRM for finite classes with constant $(1+\varepsilon)^2$
-- statement:
--   A fast-rate SRM learning guarantee (counterpart of Theorem 4.2) for a countable family of finite hypothesis sets, with multiplicative constant arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. For each $k\ge1$ let $H_k=\{g_{k,0},\dots,g_{k,N_k-1}\}$ be a finite hypothesis set, each member having a measurable disagreement set with $c$. Fix $0<\varepsilon\le1$, $\delta>0$ and a sample size $m\ge1$. Put
--   $$L_k=\log\frac{\pi^2k^2N_k}{3\delta},\qquad\mathrm{pen}(k)=\frac{1+\varepsilon}{2\varepsilon m}L_k .$$
--   Let $h_{\mathrm{SRM}}(S)\in H_{k_{\mathrm{sel}}(S)}$, with $k_{\mathrm{sel}}(S)\ge1$, minimize $\widehat R_S(h)+\mathrm{pen}(k)$ over $k\ge1$ and $h\in H_k$, as in (4.4). Then, with probability at least $1-\delta$ over $S\sim D^m$, for all $k\ge1$ and $h\in H_k$,
--   $$R(h_{\mathrm{SRM}})\le(1+\varepsilon)^2R(h)+\frac{(1+\varepsilon)(3+\varepsilon)}{2\varepsilon m}L_k .$$
--
--   Compared with Theorem 4.2's $R(h)+2\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}+\sqrt{2\log(3/\delta)/m}$, the deviation terms here are logarithmic, $O(\log(kN_k/\delta)/(\varepsilon m))$, and the multiplicative constant $(1+\varepsilon)^2$ tends to $1$. For $\varepsilon=1$ compare `srm_finite_classes_factor_three_oracle`, which has the constant $3$.
--
--   **Formalization Note.** Hypothesis sets are indexed as `g k : Fin (N k) → X → Y`. The selection rule need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (structural risk minimization), SRM objective eq. (4.4) and Theorem 4.2 with its union-bound proof, pp. 65-66; exponential-moment (Chernoff) bounds of Appendix D for finite hypothesis sets

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Near-optimal-constant fast-rate SRM guarantee for a countable union of finite hypothesis sets
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.3,
SRM objective (4.4) and Theorem 4.2, pp. 65-66): for `0 < ε ≤ 1`, if `h_SRM` minimizes
`R̂_S(h) + (1+ε) log(π² k² |H_k| / (3δ))/(2ε m)` over `k ≥ 1, h ∈ H_k`, then with probability at least
`1 − δ`, `R(h_SRM) ≤ (1+ε)² R(h) + (1+ε)(3+ε) log(π² k² |H_k| / (3δ))/(2ε m)` for all `k ≥ 1`,
`h ∈ H_k`. -/
theorem srm_finite_classes_one_plus_eps_oracle {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (N : ℕ → ℕ) (g : (k : ℕ) → Fin (N k) → X → Y)
    (hA : ∀ k j, MeasurableSet {x | g k j x ≠ c x}) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ)
    (ksel : (Fin m → X) → ℕ) (hsel : (Fin m → X) → X → Y) (hk1 : ∀ S, 1 ≤ ksel S)
    (hmem : ∀ S, ∃ j, hsel S = g (ksel S) j)
    (hopt : ∀ S k (j : Fin (N k)), 1 ≤ k →
      EmpiricalError S c (hsel S) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (ksel S : ℝ) ^ 2 * N (ksel S) / (3 * δ)) / (2 * ε * m) ≤
        EmpiricalError S c (g k j) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) / (2 * ε * m)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ k : ℕ, 1 ≤ k → ∀ j : Fin (N k), GeneralizationError D c (hsel S) ≤
          (1 + ε) ^ 2 * GeneralizationError D c (g k j) +
            (1 + ε) * (3 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 * N k / (3 * δ)) /
              (2 * ε * m)}).toReal := by sorry

end FoundationsML.ModelSelection
