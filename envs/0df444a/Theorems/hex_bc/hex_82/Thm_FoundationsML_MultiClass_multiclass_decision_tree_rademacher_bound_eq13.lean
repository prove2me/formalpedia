-- Prove2me | Theorems.hex_bc.hex_82.Thm_FoundationsML_MultiClass_multiclass_decision_tree_rademacher_bound_eq13
-- name    : FoundationsML.MultiClass.multiclass_decision_tree_rademacher_bound_eq13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:35:01.476847+00:00
-- url     : https://prove2.me/theorems/bc820c3c-6b56-58c2-9a51-baf816a1a47e
-- title:
--   Multi-class decision trees $T_n$: $\widehat{\mathfrak R}_S(T_n)\le\sqrt{(4n+2)\log_2(d+2)\log(m+1)/m}$ (Eq. (13))
-- statement:
--   This theorem is Eq. (13) of Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014): an upper bound on the Rademacher complexity of the family $T_n$ of multi-class decision trees. MDeepBoost uses this bound as the complexity penalty of $T_n$ when it boosts deep trees.
--
--   **Setting.** A multi-class binary decision tree in dimension $d$ is a pair $(t,h)$.
--
--   - $t$ is a binary tree whose internal nodes ask threshold questions $x_j\le\theta$, $j\in[1,d]$.
--   - $h=(h_l)_{l\in\mathrm{Leaves}(t)}$ assigns to each leaf $l$ a probability distribution $h_l$ on the finite, nonempty label set $\mathcal Y$.
--   - The tree scores a pair $(x,y)\in\mathbb R^d\times\mathcal Y$ by $h_{t(x)}(y)\in[0,1]$, where $t(x)$ is the leaf reached by $x$.
--
--   Let $T_n$ be the family of these score functions for trees with at most $n$ internal nodes, i.e. at most $n+1$ leaves. Let $S=((x_1,y_1),\dots,(x_m,y_m))$, $m\ge1$, be a labeled sample.
--
--   **Statement.**
--   $$
--   \widehat{\mathfrak R}_S(T_n)\le\sqrt{\frac{(4n+2)\log_2(d+2)\log(m+1)}{m}} .
--   $$
--   Since the bound holds for every sample, it also bounds $\mathfrak R_m(T_n)$, which is the form of Eq. (13). The family with exactly $n$ internal nodes is a subfamily, so the bound applies to it as well.
--
--   **Formalization Note.** A tree is a `ThresholdTree d (Y → ℝ)` from `Definitions.Def_FoundationsML_MultiClass_ThresholdTree` whose leaf labels are score vectors. The leaf count is `leafPaths.length`. The distribution constraint is imposed on every prediction `t.predict x`, which constrains every reachable leaf. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`, on the sample space $\mathbb R^d\times\mathcal Y$.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 4 (Experiments), Eq. (13): Rademacher complexity bound for the family T_n of multi-class binary decision trees with n internal nodes in dimension d, a tree (t,h) scoring (x,y) by h_{t(x)}(y) with leaf distributions h_l; derivation in Appendix J (supplement); base classifiers map X x Y to [0,1] as in Theorem 1

import Mathlib
import Definitions.hex_d2.hex_88.Def_FoundationsML_MultiClass_ThresholdTree
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem multiclass_decision_tree_rademacher_bound_eq13 {Y : Type} [Fintype Y] [Nonempty Y] {m d n : ℕ} (hm : 0 < m)
    (S : Fin m → (Fin d → ℝ) × Y) :
    let Tn : Set ((Fin d → ℝ) × Y → ℝ) := {g | ∃ t : ThresholdTree d (Y → ℝ),
      t.leafPaths.length ≤ n + 1 ∧ (∀ x, (∀ y, 0 ≤ t.predict x y) ∧ ∑ y, t.predict x y = 1) ∧
      g = fun z => t.predict z.1 z.2}
    EmpiricalRademacherComplexity Tn S ≤
      Real.sqrt ((4 * n + 2) * Real.logb 2 (d + 2) * Real.log (m + 1) / m) := by sorry

end FoundationsML.MultiClass
