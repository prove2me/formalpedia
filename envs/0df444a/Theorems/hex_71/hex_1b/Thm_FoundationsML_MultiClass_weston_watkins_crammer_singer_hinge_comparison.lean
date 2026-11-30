-- Prove2me | Theorems.hex_71.hex_1b.Thm_FoundationsML_MultiClass_weston_watkins_crammer_singer_hinge_comparison
-- name    : FoundationsML.MultiClass.weston_watkins_crammer_singer_hinge_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:37:09.809078+00:00
-- url     : https://prove2.me/theorems/711b17ab-ad49-496e-bef3-4eec2b071d1e
-- title:
--   Crammer–Singer (max) vs. Weston–Watkins (sum) multi-class hinge penalties
-- statement:
--   Let $\mathcal Y$ be a finite label set with $k=|\mathcal Y|\ge2$ classes, $E$ a real inner-product space, $\Phi:\mathcal X\to E$ a feature map, $W=(w_l)_{l\in\mathcal Y}$ weight vectors in $E$, $(x_1,y_1),\dots,(x_m,y_m)$ a labeled sample and $C\ge0$. For each sample point $i$ and each wrong label $l\neq y_i$, the pairwise margin violation is
--   $$
--   \xi_{il}=\max\Bigl(0,\,1-\bigl(\langle w_{y_i},\Phi(x_i)\rangle-\langle w_l,\Phi(x_i)\rangle\bigr)\Bigr).
--   $$
--   Weston and Watkins penalize the sum $\sum_{l\neq y_i}\xi_{il}$ of these slacks. Crammer and Singer replace it by the maximum $\xi_i=\max_{l\neq y_i}\xi_{il}$; this is the multi-class SVM of the chapter.
--
--   1. For each $i$,
--   $$
--   \max_{l\neq y_i}\xi_{il}\;\le\;\sum_{l\neq y_i}\xi_{il}\;\le\;(k-1)\max_{l\neq y_i}\xi_{il}.
--   $$
--   2. Consequently, for every $W$ the Crammer–Singer objective is at most the Weston–Watkins objective:
--   $$
--   \tfrac12\sum_{l}\|w_l\|^2+C\sum_{i=1}^m\max_{l\neq y_i}\xi_{il}\;\le\;\tfrac12\sum_{l}\|w_l\|^2+C\sum_{i=1}^m\sum_{l\neq y_i}\xi_{il}.
--   $$
--
--   This quantifies the simplification described in the chapter notes (p. 236). Replacing the sum of the slack variables attached to $x_i$ by their maximum reduces the number of slack variables from one per wrong label to one per point. The resulting penalty is never larger, and smaller by at most the factor $k-1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.6 Chapter notes, p. 236 (Weston–Watkins sum of slacks vs. Crammer–Singer maximum slack); multi-class SVM of Section 9.3.1

import Mathlib

namespace FoundationsML.MultiClass

theorem weston_watkins_crammer_singer_hinge_comparison {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → E) (x : Fin m → X) (y : Fin m → Y) (C : ℝ) (hC : 0 ≤ C) (W : Y → E) :
    (∀ i, (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) ≤
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ∧
      ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) ≤
      ((Fintype.card Y : ℝ) - 1) * (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))))) ∧
    (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun l => max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i))))) ≤
      (1 / 2) * ∑ l, ‖W l‖ ^ 2 + C * ∑ i, ∑ l ∈ Finset.univ.erase (y i),
        max 0 (1 - (inner ℝ (W (y i)) (Φ (x i)) - inner ℝ (W l) (Φ (x i)))) := by sorry

end FoundationsML.MultiClass
