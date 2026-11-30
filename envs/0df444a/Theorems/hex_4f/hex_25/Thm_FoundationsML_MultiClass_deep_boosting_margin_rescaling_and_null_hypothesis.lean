-- Prove2me | Theorems.hex_4f.hex_25.Thm_FoundationsML_MultiClass_deep_boosting_margin_rescaling_and_null_hypothesis
-- name    : FoundationsML.MultiClass.deep_boosting_margin_rescaling_and_null_hypothesis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:32.586172+00:00
-- url     : https://prove2.me/theorems/4f2546e6-64dd-56e0-907f-84e95871ff59
-- title:
--   Rescaling invariance of the multi-class margin and the null-hypothesis relaxation $\sum_t\alpha_t\le1$ (Kuznetsov–Mohri–Syed, Sec. 3.1)
-- statement:
--   This theorem records the two elementary reductions that Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.1) use to turn their margin bound into the optimization problem (4).
--
--   **Setting.** Let $\mathcal Y$ be a finite label set with at least two labels, and let $h_1,\dots,h_T:\mathcal X\times\mathcal Y\to\mathbb R$ be base scoring functions. For $\alpha\in\mathbb R^T$ put $f_\alpha=\sum_t\alpha_th_t$, and define the multi-class margin
--   $$
--   \rho_{f_\alpha}(x,y)=f_\alpha(x,y)-\max_{y'\ne y}f_\alpha(x,y').
--   $$
--
--   **Statement.**
--
--   1. (Homogeneity.) For every $c>0$: $\rho_{f_{c\alpha}}=c\,\rho_{f_\alpha}$.
--   2. (Same generalization error.) For every $c>0$, the misclassification events coincide: $\{(x,y):\rho_{f_{c\alpha}}(x,y)\le0\}=\{(x,y):\rho_{f_\alpha}(x,y)\le0\}$. Hence $f$ and $f/\rho$ have the same generalization error under any distribution.
--   3. (Margin loss at scale $\rho$.) For every $\rho>0$ and every sample $(x_1,y_1),\dots,(x_m,y_m)$,
--   $$\{i:\rho_{f_\alpha}(x_i,y_i)\le\rho\}=\{i:\rho_{f_{\alpha/\rho}}(x_i,y_i)\le1\},$$
--   so the empirical $\rho$-margin loss of $f$ equals the empirical $1$-margin loss of $f/\rho$.
--   4. (Null hypothesis, footnote 1.) If $\alpha\ge0$ and $\sum_t\alpha_t\le1$, then adjoining the null hypothesis $h_{T+1}=0$ with weight $1-\sum_t\alpha_t$ yields a weight vector $\alpha'\ge0$ with $\sum_{t\le T+1}\alpha'_t=1$ and $f_{\alpha'}=f_\alpha$.
--
--   Items 1–3 justify replacing the search over $\rho>0$ and convex weights in the bound of Theorem 3 by a search over nonnegative weights with $\sum_t\alpha_t\le1/\rho$ and a fixed margin $1$. Item 4 shows that the convex-combination condition of Theorem 3 may be relaxed to $\sum_t\alpha_t\le1$.
--
--   **Formalization Note.** The maximum over $y'\ne y$ is `Finset.sup'` over $\mathcal Y\setminus\{y\}$. The augmented family is `Fin.snoc h 0`, indexed by `Fin (T+1)`.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.1: passage from problem (3) to problem (4) ('for any rho > 0, f and f/rho admit the same generalization error') and footnote 1 ('The condition sum alpha_t = 1 of Theorem 3 can be relaxed to sum alpha_t <= 1 ... use a null hypothesis')

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deep_boosting_margin_rescaling_and_null_hypothesis {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {T m : ℕ}
    (h : Fin T → X → L → ℝ) :
    let f : (Fin T → ℝ) → X → L → ℝ := fun α x l => ∑ t, α t * h t x l
    let ρ : (Fin T → ℝ) → X → L → ℝ := fun α x l =>
      f α x l - (univ.erase l).sup' univ_nontrivial.erase_nonempty (fun l' => f α x l')
    (∀ (c : ℝ), 0 < c → ∀ α x l, ρ (c • α) x l = c * ρ α x l) ∧
    (∀ (c : ℝ), 0 < c → ∀ α, {p : X × L | ρ (c • α) p.1 p.2 ≤ 0} = {p : X × L | ρ α p.1 p.2 ≤ 0}) ∧
    (∀ (r : ℝ), 0 < r → ∀ α (x : Fin m → X) (y : Fin m → L),
      (univ.filter fun i => ρ α (x i) (y i) ≤ r) = (univ.filter fun i => ρ (r⁻¹ • α) (x i) (y i) ≤ 1)) ∧
    (∀ α : Fin T → ℝ, (∀ t, 0 ≤ α t) → ∑ t, α t ≤ 1 →
      ∃ α' : Fin (T + 1) → ℝ, (∀ t, 0 ≤ α' t) ∧ ∑ t, α' t = 1 ∧
        ∀ x l, ∑ t, α' t * (Fin.snoc h (fun _ _ => 0) : Fin (T + 1) → X → L → ℝ) t x l = f α x l) := by sorry

end FoundationsML.MultiClass
