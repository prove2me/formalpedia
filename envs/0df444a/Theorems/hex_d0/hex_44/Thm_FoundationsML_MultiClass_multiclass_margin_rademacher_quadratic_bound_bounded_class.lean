-- Prove2me | Theorems.hex_d0.hex_44.Thm_FoundationsML_MultiClass_multiclass_margin_rademacher_quadratic_bound_bounded_class
-- name    : FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound_bounded_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:45.105249+00:00
-- url     : https://prove2.me/theorems/d044b616-2898-5e92-b08b-cfa02423680d
-- title:
--   Multiclass margin class, bounded families: $\mathbb E\sup|\sum\varepsilon_jm_f(x_j,y_j)|\le M(2M-1)\,R_n(\mathcal F)$ (Koltchinskii–Panchenko, Thm 11)
-- statement:
--   This is the Rademacher-complexity estimate for the class of multiclass margins in the proof of Theorem 11 of Koltchinskii and Panchenko, stated, as in the paper, for an arbitrary (possibly infinite) **uniformly bounded** class of scoring functions, with genuine suprema.
--
--   Let $\mathcal Y$ be a set of $M\ge2$ labels, $(x_1,y_1),\dots,(x_n,y_n)$ a fixed labeled sample, and $\tilde{\mathcal F}$ a nonempty family of scoring functions $f:S\times\mathcal Y\to\mathbb R$ that is uniformly bounded: $|f(x,y)|\le B$ for all $f\in\tilde{\mathcal F}$, $x\in S$, $y\in\mathcal Y$. The margin of $f$ on a labeled example $(x,y)$ is
--   $$
--   m_f(x,y)=f(x,y)-\max_{y'\neq y}f(x,y'),
--   $$
--   and $\mathcal F=\{f(\cdot,y):f\in\tilde{\mathcal F},\ y\in\mathcal Y\}$ is the class of all score coordinates. With independent Rademacher signs $\varepsilon_1,\dots,\varepsilon_n$,
--   $$
--   \mathbb E\sup_{f\in\tilde{\mathcal F}}\Bigl|\sum_{j=1}^n\varepsilon_j\,m_f(x_j,y_j)\Bigr|\ \le\ M(2M-1)\ \mathbb E\sup_{g\in\mathcal F}\Bigl|\sum_{j=1}^n\varepsilon_j\,g(x_j)\Bigr| .
--   $$
--
--   Combined with a general margin bound in terms of Rademacher complexities, this gives the generalization bound of Theorem 11, whose complexity term is $\frac{8M(2M-1)}{\delta}R_n(\mathcal F)$, quadratic in the number of classes. The bounded-class form applies directly to the infinite hypothesis classes of interest, such as linear scoring functions with bounded weights on bounded inputs.
--
--   **Formalization Note** Labels are `Fin (l+2)`, so $M=l+2$, and $\max_{y'\neq y}$ ranges over $y'=$ `y.succAbove r` with $r\in$ `Fin (l+1)`. The family is indexed by an arbitrary nonempty type $K$, $\mathcal F$ by $K\times\mathcal Y$, and the suprema are `⨆`, which are finite by the uniform bound. Expectations over signs are averages $2^{-n}\sum_{s}$ over the $2^n$ sign patterns. The finite-family version is the platform theorem `multiclass_margin_rademacher_quadratic_bound`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 5, Theorem 11 and its proof, pp. 22-25 (arXiv version); stated for uniformly bounded (possibly infinite) classes with genuine suprema

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem multiclass_margin_rademacher_quadratic_bound_bounded_class {n l : ℕ} {S K : Type} [Nonempty K]
    (f : K → S → Fin (l + 2) → ℝ) (x : Fin n → S) (y : Fin n → Fin (l + 2))
    (hf : ∃ B : ℝ, ∀ a x' y', |f a x' y'| ≤ B) :
    let m : K → S → Fin (l + 2) → ℝ := fun a x' y' =>
      f a x' y' - univ.sup' univ_nonempty fun r : Fin (l + 1) => f a x' (y'.succAbove r)
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ a : K,
        |∑ j, (if s j then 1 else -1) * m a (x j) (y j)|) ≤
      ((l + 2) * (2 * (l + 2) - 1)) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ ay : K × Fin (l + 2), |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|)) := by sorry

end FoundationsML.MultiClass
