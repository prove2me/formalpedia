-- Prove2me | Theorems.hex_95.hex_fc.Thm_FoundationsML_MultiClass_top_down_tree_gini_leaf_selection
-- name    : FoundationsML.MultiClass.top_down_tree_gini_leaf_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:32:55.353934+00:00
-- url     : https://prove2.me/theorems/95fc6bfb-31cc-5621-b33b-c7eb43e54820
-- title:
--   A leaf with $w\ge\epsilon/2t$, $\min(q,1-q)\ge\epsilon/2$ gives Gini drop $\ge\gamma^2G^3/(128t)$ (Kearns–Mansour, Thm 8)
-- statement:
--   This is the leaf-selection step in the Kearns–Mansour analysis of top-down decision-tree learning with the Gini criterion (Kearns–Mansour, proof of Theorem 8, Eqs. (37)–(39)).
--
--   Consider a decision tree with $L$ leaves $\ell$. Leaf $\ell$ is reached with probability $w(\ell)\ge0$, where $\sum_\ell w(\ell)\le1$, and has positive fraction $q(\ell)\in[0,1]$. The training error and the Gini potential of the tree are
--
--   $$
--   \epsilon=\sum_\ell w(\ell)\min\{q(\ell),1-q(\ell)\},\qquad G=\sum_\ell w(\ell)\,4q(\ell)(1-q(\ell)).
--   $$
--
--   Let $t\ge1$ with $L\le 2t$; a tree built by $t$ splits has $t+1\le 2t$ leaves. Then for every real $\gamma$:
--
--   1. $G\le 4\epsilon$;
--   2. if $\epsilon>0$, there is a leaf $\ell$ with
--   $$
--   w(\ell)\ge\frac{\epsilon}{2t}\qquad\text{and}\qquad \min\{q(\ell),1-q(\ell)\}\ge\frac{\epsilon}{2},
--   $$
--   and for this leaf
--   $$
--   w(\ell)\cdot16\gamma^2\bigl(q(\ell)(1-q(\ell))\bigr)^2\ \ge\ 4\gamma^2w(\ell)\min\{q(\ell),1-q(\ell)\}^2\ \ge\ \frac{\gamma^2\epsilon^3}{2t}\ \ge\ \frac{\gamma^2G^3}{128t}.
--   $$
--
--   Together with the Gini drop lemma (Lemma 5), splitting this leaf with a weak hypothesis reduces the potential by at least $\gamma^2G^3/(128t)$. This gives the recurrence $G_{t+1}\le G_t-\gamma^2G_t^3/(128t)$ behind the $2^{O(1/\gamma^2\epsilon^2)}$ tree-size bound.
--
--   **Formalization Note** Leaves are `Fin L`. The source counts at most $t$ leaves; the statement here allows up to $2t$ leaves.
-- source:
--   Kearns and Mansour, On the Boosting Ability of Top-Down Decision Tree Learning Algorithms, J. Comput. Syst. Sci. 58(1):109-128, 1999 (STOC 1996), https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, Section 5.4, pp. 11-12, proof of Theorem 8, Eqs. (37)-(40)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem top_down_tree_gini_leaf_selection (L t : ℕ) (ht : 0 < t) (hL : L ≤ 2 * t) (w q : Fin L → ℝ)
    (hw : ∀ ℓ, 0 ≤ w ℓ) (hsum : ∑ ℓ, w ℓ ≤ 1) (hq : ∀ ℓ, 0 ≤ q ℓ ∧ q ℓ ≤ 1) (γ : ℝ) :
    let ε : ℝ := ∑ ℓ, w ℓ * min (q ℓ) (1 - q ℓ)
    let G : ℝ := ∑ ℓ, w ℓ * (4 * q ℓ * (1 - q ℓ))
    G ≤ 4 * ε ∧
    (0 < ε → ∃ ℓ, ε / (2 * t) ≤ w ℓ ∧ ε / 2 ≤ min (q ℓ) (1 - q ℓ) ∧
      4 * γ ^ 2 * w ℓ * min (q ℓ) (1 - q ℓ) ^ 2 ≤ w ℓ * (16 * γ ^ 2 * (q ℓ * (1 - q ℓ)) ^ 2) ∧
      γ ^ 2 * ε ^ 3 / (2 * t) ≤ 4 * γ ^ 2 * w ℓ * min (q ℓ) (1 - q ℓ) ^ 2 ∧
      γ ^ 2 * G ^ 3 / (128 * t) ≤ γ ^ 2 * ε ^ 3 / (2 * t)) := by sorry

end FoundationsML.MultiClass
