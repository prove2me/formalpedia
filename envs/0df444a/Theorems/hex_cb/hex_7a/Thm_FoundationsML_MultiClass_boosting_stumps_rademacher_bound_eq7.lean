-- Prove2me | Theorems.hex_cb.hex_7a.Thm_FoundationsML_MultiClass_boosting_stumps_rademacher_bound_eq7
-- name    : FoundationsML.MultiClass.boosting_stumps_rademacher_bound_eq7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:17.8476+00:00
-- url     : https://prove2.me/theorems/cb7a4142-8a06-59bc-9d7d-840e46bcb5bc
-- title:
--   Boosting stumps in dimension $d$: at most $2md$ patterns and $\widehat{\mathfrak R}_S\le\sqrt{2\log(2md)/m}$ (DeepBoost, Eq. (7))
-- statement:
--   This is the complexity estimate (7) of Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 4) for boosting stumps, the simplest base family used in their DeepBoost experiments.
--
--   **Setting.** Let $d\ge1$ and let $H^{\rm stumps}_1$ be the family of boosting stumps on $\mathbb R^d$, the functions
--   $$
--   h_{c,\theta,s}(x)=\begin{cases}s,&x_c\le\theta,\\-s,&x_c>\theta,\end{cases}\qquad c\in\{1,\dots,d\},\ \theta\in\mathbb R,\ s\in\{-1,+1\}.
--   $$
--   Let $S=(x_1,\dots,x_m)$, $m\ge1$, be a sample of points of $\mathbb R^d$.
--
--   **Statement.**
--
--   1. There is a set $P$ of at most $2md$ sign vectors in $\{-1,+1\}^m$ containing every pattern $(h(x_1),\dots,h(x_m))$, $h\in H^{\rm stumps}_1$. In particular $\Pi_{H^{\rm stumps}_1}(m)\le2md$.
--   2. The empirical Rademacher complexity satisfies
--   $$
--   \widehat{\mathfrak R}_S\big(H^{\rm stumps}_1\big)\le\sqrt{\frac{2\log(2md)}{m}} .
--   $$
--
--   Since the bound holds for every sample, it also bounds $\mathfrak R_m(H^{\rm stumps}_1)$, which is inequality (7) of the paper. This makes the capacity penalty $r_t$ of DeepBoost explicit for stumps.
--
--   **Formalization Note.** Points are vectors `Fin d → ℝ` and stumps are the functions `fun x => if x c ≤ θ then s else -s` with $s=\pm1$. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, 'for the family H^stumps_1 of boosting stumps in dimension d, Pi(m) <= 2md, since there are 2m distinct threshold functions for each dimension with m points. Thus ... R_m(H^stumps_1) <= sqrt(2 log(2md)/m) (7)'

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem boosting_stumps_rademacher_bound_eq7 {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {h | ∃ (c : Fin d) (θ s : ℝ), (s = 1 ∨ s = -1) ∧
      h = fun x => if x c ≤ θ then s else -s}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ 2 * m * d ∧ (∀ h ∈ H, (fun i => h (S i)) ∈ P) ∧
      ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) ∧
    EmpiricalRademacherComplexity H S ≤ Real.sqrt (2 * Real.log (2 * m * d) / m) := by sorry

end FoundationsML.MultiClass
