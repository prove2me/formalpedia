-- Prove2me | Theorems.hex_64.hex_40.Thm_FoundationsML_MultiClass_multiclass_margin_rademacher_quadratic_bound
-- name    : FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:02:29.902041+00:00
-- url     : https://prove2.me/theorems/64406592-54f5-5258-af82-f6400e4f42f9
-- title:
--   Multiclass margin class: $\mathbb E\sup|\sum\varepsilon_jm_f(x_j,y_j)|\le M(2M-1)\,R_n(\mathcal F)$ (Koltchinskii–Panchenko, Thm 11)
-- statement:
--   This is the Rademacher-complexity estimate for the class of multiclass margins in Koltchinskii and Panchenko's multiclass margin bound (Koltchinskii–Panchenko, proof of Theorem 11), for a finite class on a fixed sample.
--
--   Let $\mathcal Y$ be a set of $M\ge2$ labels, $(x_1,y_1),\dots,(x_n,y_n)$ a fixed labeled sample, and $\tilde{\mathcal F}$ a finite nonempty family of scoring functions $f:S\times\mathcal Y\to\mathbb R$. The margin of $f$ on a labeled example $(x,y)$ is
--
--   $$
--   m_f(x,y)=f(x,y)-\max_{y'\neq y}f(x,y'),
--   $$
--
--   and $\mathcal F=\{f(\cdot,y):f\in\tilde{\mathcal F},\ y\in\mathcal Y\}$ is the class of all score coordinates. With independent Rademacher signs $\varepsilon_j$,
--
--   $$
--   \mathbb E\sup_{f\in\tilde{\mathcal F}}\Bigl|\sum_{j=1}^n\varepsilon_j\,m_f(x_j,y_j)\Bigr|\ \le\ M(2M-1)\ \mathbb E\sup_{g\in\mathcal F}\Bigl|\sum_{j=1}^n\varepsilon_j\,g(x_j)\Bigr| .
--   $$
--
--   Combined with a general margin bound in terms of Rademacher complexities, this gives the generalization bound of Theorem 11, whose complexity term is $\frac{8M(2M-1)}{\delta}R_n(\mathcal F)$, quadratic in the number of classes.
--
--   **Formalization Note** Labels are `Fin (l+2)`, so $M=l+2$, and $\max_{y'\neq y}$ ranges over $y'=$ `y.succAbove r` with $r\in$ `Fin (l+1)`. The family is indexed by a finite nonempty type $\kappa$, and $\mathcal F$ is indexed by $\kappa\times\mathcal Y$. Expectations over signs are averages $2^{-n}\sum_{s\in\{0,1\}^n}$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Theorem 11 and its proof, pp. 22-25 (arXiv version); cited in Mohri-Rostamizadeh-Talwalkar, Foundations of Machine Learning, Chapter 9 notes (quadratic dependency on the number of classes)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem multiclass_margin_rademacher_quadratic_bound {n l : ℕ} {S κ : Type*} [Fintype κ] [Nonempty κ]
    (f : κ → S → Fin (l + 2) → ℝ) (x : Fin n → S) (y : Fin n → Fin (l + 2)) :
    -- margin of the labeled example `(x, y)` for the scoring function `f a`
    let m : κ → S → Fin (l + 2) → ℝ := fun a x' y' =>
      f a x' y' - univ.sup' univ_nonempty fun r : Fin (l + 1) => f a x' (y'.succAbove r)
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a =>
        |∑ j, (if s j then 1 else -1) * m a (x j) (y j)|) ≤
      ((l + 2) * (2 * (l + 2) - 1)) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        univ.sup' univ_nonempty (fun ay : κ × Fin (l + 2) =>
          |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|)) := by sorry

end FoundationsML.MultiClass
