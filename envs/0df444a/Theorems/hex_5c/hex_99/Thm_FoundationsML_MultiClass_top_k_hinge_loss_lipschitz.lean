-- Prove2me | Theorems.hex_5c.hex_99.Thm_FoundationsML_MultiClass_top_k_hinge_loss_lipschitz
-- name    : FoundationsML.MultiClass.top_k_hinge_loss_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:58:10.133924+00:00
-- url     : https://prove2.me/theorems/5c996a90-bc9d-5cd0-a09c-a9d377b1213c
-- title:
--   Top-$k$ hinge loss is Lipschitz w.r.t. the $\ell_2$ variant with pair $(1/\sqrt k,1)$ and $2$-Lipschitz w.r.t. $\ell_\infty$
-- statement:
--   This is the Lipschitz property of the top-$k$ hinge loss of Lapin, Hein and Schiele, established by Lei, Dogan, Zhou and Kloft (Example 6) to derive generalization bounds for the top-$k$ multi-class SVM.
--
--   Let $c$ be the number of classes, $1\le k\le c$, and $y\in\{1,\dots,c\}$ a label. For $t\in\mathbb R^c$ let $a_j(t)=\mathbb 1_{y\ne j}+t_j-t_y$, and let $a_{[1]}\ge a_{[2]}\ge\dots\ge a_{[c]}$ be these numbers sorted in decreasing order. The **top-$k$ hinge loss** is
--   $$
--   \Psi^k_y(t)=\max\Big\{0,\ \frac1k\sum_{j=1}^ka_{[j]}(t)\Big\}=\max\Big\{0,\ \frac1k\max_{A\subseteq\{1,\dots,c\},\ |A|=k}\ \sum_{j\in A}a_j(t)\Big\},
--   $$
--   where the second form uses the identity that the sum of the $k$ largest entries of a vector is the largest sum over $k$-element index sets. Then for all $t,t'\in\mathbb R^c$:
--
--   1. $\Psi^k_y$ is Lipschitz with respect to the variant of the $\ell_2$-norm with constant pair $(1/\sqrt k,1)$ and index $y$:
--   $$
--   |\Psi^k_y(t)-\Psi^k_y(t')|\le\frac1{\sqrt k}\|t-t'\|_2+|t_y-t'_y| ;
--   $$
--   2. $\Psi^k_y$ is $2$-Lipschitz with respect to $\|\cdot\|_\infty$: if $|t_j-t'_j|\le M$ for all $j$, then $|\Psi^k_y(t)-\Psi^k_y(t')|\le2M$.
--
--   Fed into the structural lemma for Gaussian complexities, the constant pair $(1/\sqrt k,1)$ yields an error bound for the top-$k$ MC-SVM that decreases in $k$.
--
--   **Formalization Note** The loss is defined through the maximum over $k$-element subsets (`Finset.sup'` over `univ.powersetCard k`), which is the paper's identity (66). The $\ell_\infty$ statement is phrased with an arbitrary bound $M$ on all coordinate differences.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.2, Example 6 (eq. (28)), p. 16; proof in Section 6.4 (eqs. (65)-(66)), p. 35

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem top_k_hinge_loss_lipschitz (c k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c) (y : Fin c) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : (Fin c → ℝ) → ℝ := fun t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    (∀ t t' : Fin c → ℝ, |Ψ t - Ψ t'| ≤
        (1 / Real.sqrt k) * Real.sqrt (∑ j, (t j - t' j) ^ 2) + |t y - t' y|) ∧
    (∀ t t' : Fin c → ℝ, ∀ M : ℝ, (∀ j, |t j - t' j| ≤ M) → |Ψ t - Ψ t'| ≤ 2 * M) := by sorry

end FoundationsML.MultiClass
