-- Prove2me | Theorems.hex_d3.hex_b8.Thm_FoundationsML_MultiClass_depth_two_stumps_rademacher_bound_eq8
-- name    : FoundationsML.MultiClass.depth_two_stumps_rademacher_bound_eq8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:01:06.330735+00:00
-- url     : https://prove2.me/theorems/d3b82454-5fb7-57ae-9723-831f78e248f8
-- title:
--   Depth-2 stumps $H^{\mathrm{stumps}}_2$: at most $16d(d-1)(m+1)^2$ patterns and $\widehat{\mathfrak R}_S\le\sqrt{2\log(16d(d-1)(m+1)^2)/m}$
-- statement:
--   This theorem gives a pattern count and Rademacher bound for the second family of base classifiers used by DeepBoost (Cortes, Mohri and Syed, *Deep Boosting*, ICML 2014, Section 4, Eq. (8)). The family is $H^{\mathrm{stumps}}_2$: depth-2 decision trees whose two internal nodes at depth 1 ask the same question.
--
--   **Setting.** Let $d\ge2$, and let $S=(x_1,\dots,x_m)$, $m\ge1$, be a sample in $\mathbb R^d$. A tree in $H^{\mathrm{stumps}}_2$ asks $x_i\le a$ at the root and $x_j\le b$ at both children, with $i\ne j$. Its four leaves carry arbitrary labels in $\{\pm1\}$. Equivalently, it is the function
--   $$
--   h(x)=g\big([x_i\le a],[x_j\le b]\big),\qquad g:\{\text{true},\text{false}\}^2\to\{\pm1\}.
--   $$
--
--   **Statement.**
--
--   1. There is a set $P\subseteq\{\pm1\}^m$ with $|P|\le16\,d(d-1)(m+1)^2$ that contains the pattern $(h(x_1),\dots,h(x_m))$ of every $h\in H^{\mathrm{stumps}}_2$. In particular, $\Pi_{H^{\mathrm{stumps}}_2}(m)\le16\,d(d-1)(m+1)^2$.
--   2. The empirical Rademacher complexity satisfies
--   $$
--   \widehat{\mathfrak R}_S\big(H^{\mathrm{stumps}}_2\big)\le\sqrt{\frac{2\log\big(16\,d(d-1)(m+1)^2\big)}{m}} .
--   $$
--
--   The paper states $\Pi(m)\le(2m)^2\,d(d-1)/2$, which gives $\sqrt{2\log(2m^2d(d-1))/m}$. Here the count is made explicit, and every leaf labeling is allowed. The two bounds differ only by a constant factor inside the logarithm, and both grow like $\sqrt{2\log(m^2d^2)/m}$.
--
--   **Formalization Note.** The family is the set of functions $x\mapsto g(\mathrm{decide}(x_i\le a),\mathrm{decide}(x_j\le b))$ with $i\ne j$ and $g$ valued in $\{1,-1\}$. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, Eq. (8): the family H^stumps_2 of depth-2 decision trees with the same question at both internal nodes of depth 1 (growth-function bound R_m(H) <= sqrt(2 log Pi_H(m) / m)); proved here with an explicit pattern count 16 d(d-1)(m+1)^2 in place of the paper's (2m)^2 d(d-1)/2

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem depth_two_stumps_rademacher_bound_eq8 {m d : ℕ} (hm : 0 < m) (hd : 2 ≤ d) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {h | ∃ (i j : Fin d) (a b : ℝ) (g : Bool → Bool → ℝ),
      i ≠ j ∧ (∀ u v, g u v = 1 ∨ g u v = -1) ∧
      h = fun x => g (decide (x i ≤ a)) (decide (x j ≤ b))}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ 16 * d * (d - 1) * (m + 1) ^ 2 ∧
      (∀ h ∈ H, (fun k => h (S k)) ∈ P) ∧ ∀ v ∈ P, ∀ k, v k = 1 ∨ v k = -1) ∧
    EmpiricalRademacherComplexity H S ≤
      Real.sqrt (2 * Real.log ((16 * d * (d - 1) * (m + 1) ^ 2 : ℕ) : ℝ) / m) := by sorry

end FoundationsML.MultiClass
