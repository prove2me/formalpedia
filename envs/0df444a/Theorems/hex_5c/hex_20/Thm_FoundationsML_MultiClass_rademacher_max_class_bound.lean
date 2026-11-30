-- Prove2me | Theorems.hex_5c.hex_20.Thm_FoundationsML_MultiClass_rademacher_max_class_bound
-- name    : FoundationsML.MultiClass.rademacher_max_class_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:55:12.969658+00:00
-- url     : https://prove2.me/theorems/5c20e035-4f27-5f08-b940-85f849506a66
-- title:
--   Rademacher complexity of maxima: $\mathbb E\|\sum\varepsilon_i\delta_{X_i}\|_{\mathcal H^{(l)}}\le 2l\,\mathbb E\|\sum\varepsilon_i\delta_{X_i}\|_{\mathcal H}$ (Koltchinskii–Panchenko, Lemma 2)
-- statement:
--   This is the bound on the Rademacher complexity of pointwise maxima used by Koltchinskii and Panchenko for their multiclass margin bound (Koltchinskii–Panchenko, Lemma 2 and inequality (5.1)), for a finite class evaluated on a fixed sample.
--
--   Let $X_1,\dots,X_n$ be fixed sample points and $\mathcal H$ a finite nonempty class of real functions. For $l\ge1$ let
--
--   $$
--   \mathcal H^{(l)}=\{\max(h_1,\dots,h_l):h_1,\dots,h_l\in\mathcal H\}
--   $$
--
--   be the class of pointwise maxima of $l$ members of $\mathcal H$, and let $\varepsilon_1,\dots,\varepsilon_n$ be independent Rademacher signs. Write $x_+=\max(x,0)$. Then
--
--   1. (positive parts, (5.1))
--   $$
--   \mathbb E\Bigl(\sup_{h\in\mathcal H^{(l)}}\sum_{i=1}^n\varepsilon_ih(X_i)\Bigr)_+\le l\,\mathbb E\Bigl(\sup_{h\in\mathcal H}\sum_{i=1}^n\varepsilon_ih(X_i)\Bigr)_+ ;
--   $$
--   2. (Lemma 2)
--   $$
--   \mathbb E\sup_{h\in\mathcal H^{(l)}}\Bigl|\sum_{i=1}^n\varepsilon_ih(X_i)\Bigr|\le 2l\,\mathbb E\sup_{h\in\mathcal H}\Bigl|\sum_{i=1}^n\varepsilon_ih(X_i)\Bigr| .
--   $$
--
--   For a multiclass scoring function $f(x,y)$, the margin $f(x,y)-\max_{y'\neq y}f(x,y')$ involves a maximum of $M-1$ scores. Lemma 2 therefore lets the Rademacher complexity of the margin class be controlled by that of the base class, at the cost of a factor linear in the number of classes.
--
--   **Formalization Note** The functions are given by their values $H(a)_i=h_a(X_i)$ on the sample, $a$ ranging over a finite nonempty type. A member of $\mathcal H^{(l+1)}$ is indexed by $c:\{0,\dots,l\}\to$ index type, so $l+1\ge1$ functions are combined and the factors read $l+1$ and $2(l+1)$. Expectations over signs are averages $2^{-n}\sum_{s\in\{0,1\}^n}$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Lemma 2 and inequality (5.1), pp. 22-24 (arXiv version)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem rademacher_max_class_bound {n : ℕ} (l : ℕ) {κ : Type*} [Fintype κ] [Nonempty κ] (H : κ → Fin n → ℝ) :
    -- (5.1): positive parts
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (univ.sup' univ_nonempty fun c : Fin (l + 1) → κ =>
        ∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => H (c r) i)) 0 ≤
      (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        max (univ.sup' univ_nonempty fun a => ∑ i, (if s i then 1 else -1) * H a i) 0) ∧
    -- Lemma 2: Rademacher complexity of maxima of `l + 1` functions
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c : Fin (l + 1) → κ =>
        |∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => H (c r) i)|) ≤
      2 * (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        univ.sup' univ_nonempty (fun a => |∑ i, (if s i then 1 else -1) * H a i|)) := by sorry

end FoundationsML.MultiClass
