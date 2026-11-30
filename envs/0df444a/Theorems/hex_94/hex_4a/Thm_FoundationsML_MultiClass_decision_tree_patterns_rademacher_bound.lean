-- Prove2me | Theorems.hex_94.hex_4a.Thm_FoundationsML_MultiClass_decision_tree_patterns_rademacher_bound
-- name    : FoundationsML.MultiClass.decision_tree_patterns_rademacher_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:41.082522+00:00
-- url     : https://prove2.me/theorems/944a1e60-f8e6-5b97-b7b7-23b516e95384
-- title:
--   Decision trees with $n$ internal nodes in dimension $d$: at most $(d(m+1)+3)^{2n+1}$ patterns and $\widehat{\mathfrak R}_S\le\sqrt{2(2n+1)\log(d(m+1)+3)/m}$
-- statement:
--   This theorem gives an explicit pattern count and Rademacher bound for the decision-tree families used as base classifiers in DeepBoost (Cortes, Mohri and Syed, *Deep Boosting*, ICML 2014, Section 4). It follows the growth-function route that the paper uses for stumps (Eqs. (7)–(8)), applied to the family $T_n$ of Eq. (9).
--
--   **Setting.** A decision tree over $\mathbb R^d$ (Definition 9.5 of Mohri, Rostamizadeh and Talwalkar) has internal nodes asking questions $x_i\le a$ and leaves labeled true or false. Let $T_n$ be the family of trees with at most $n+1$ leaves, i.e. at most $n$ internal nodes. Each tree is viewed as the $\pm1$-valued classifier $x\mapsto+1$ if the predicted label is true and $-1$ otherwise. Let $S=(x_1,\dots,x_m)$, $m\ge1$, be a sample in $\mathbb R^d$.
--
--   **Statement.**
--
--   1. There is a set $P$ of at most $(d(m+1)+3)^{2n+1}$ sign vectors in $\{\pm1\}^m$ containing the pattern $(h(x_1),\dots,h(x_m))$ of every $h\in T_n$. In particular $\Pi_{T_n}(m)\le(d(m+1)+3)^{2n+1}$.
--   2. The empirical Rademacher complexity satisfies
--   $$
--   \widehat{\mathfrak R}_S(T_n)\le\sqrt{\frac{2(2n+1)\log\big(d(m+1)+3\big)}{m}} .
--   $$
--
--   Like the paper's bound (9), $\mathfrak R_m(T_n)\le\sqrt{(4n+2)\log_2(d+2)\log(m+1)/m}$, this grows like $\sqrt{n\log(dm)/m}$. It gives DeepBoost an explicit capacity penalty for each tree depth.
--
--   **Formalization Note.** Trees are `ThresholdTree d Bool` from `Definitions.Def_FoundationsML_MultiClass_ThresholdTree`. The number of leaves is the length of `leafPaths`, and prediction is `ThresholdTree.predict`. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, Eq. (9) and the preceding discussion of the family T_n of decision trees with n nodes in dimension d (growth-function route of Eqs. (7)-(8)); trees as in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Definition 9.5 (Section 9.3.3)

import Mathlib
import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem decision_tree_patterns_rademacher_bound {m d n : ℕ} (hm : 0 < m) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {g | ∃ t : ThresholdTree d Bool,
      t.leafPaths.length ≤ n + 1 ∧ g = fun x => if t.predict x then (1 : ℝ) else -1}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ (d * (m + 1) + 3) ^ (2 * n + 1) ∧
      (∀ g ∈ H, (fun i => g (S i)) ∈ P) ∧ ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) ∧
    EmpiricalRademacherComplexity H S ≤
      Real.sqrt (2 * (2 * n + 1) * Real.log (d * (m + 1) + 3) / m) := by sorry

end FoundationsML.MultiClass
