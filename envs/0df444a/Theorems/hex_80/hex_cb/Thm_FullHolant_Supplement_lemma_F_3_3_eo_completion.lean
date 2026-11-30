-- Prove2me | Theorems.hex_80.hex_cb.Thm_FullHolant_Supplement_lemma_F_3_3_eo_completion
-- name    : FullHolant.Supplement.lemma_F_3_3_eo_completion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:47:40.344136+00:00
-- url     : https://prove2.me/theorems/80cb2665-6fa3-5243-aae1-f611e960bdae
-- title:
--   §F.3.2–F.3.3 — $K^{\mathsf T}K = X$, the transformability equivalence, and central support of the EO completion (F.7)
-- statement:
--   Let $K = \tfrac{1}{\sqrt 2}\begin{pmatrix}1 & 1\\ i & -i\end{pmatrix}$ be the $K$-coordinate matrix (F.1), and $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$.
--
--   1. **$K^{\mathsf T}K = X$.** For any $c \in \mathbb C$ with $c^2 = \tfrac12$ (in particular $c = 1/\sqrt2$),
--   $$(cK_0)^{\mathsf T}(cK_0) = X, \qquad K_0 = \begin{pmatrix}1&1\\ i&-i\end{pmatrix}.$$
--   2. **Transformability equivalence.** If $K^{\mathsf T}K = X$ and $KU = M$, then
--   $$U^{\mathsf T}XU = M^{\mathsf T}M.$$
--   Hence the edge conditions $M^{\mathsf T}M \in \mathcal C$ and $U^{\mathsf T}XU \in \mathcal C$ in Definition F.3.2 agree for $U = K^{-1}M$.
--   3. **EO completion, zeros appended.** Let $x \in \mathbb F_2^k$ have weight $d$ with $2d \ge k$. Appending $2d - k$ zero bits gives a string of length $k + (2d - k) = 2d$ whose doubled weight equals its length, i.e. it has charge $0$.
--   4. **EO completion, ones appended.** If instead $2d < k$, appending $k - 2d$ one bits gives a string of length $k + (k - 2d)$ and weight $k - d$, again with doubled weight equal to length.
--
--   Items 3–4 show that the EO completion $g^{\to\mathrm{EO}}$ of a single-layer signature in Equation (F.7) is supported in the central layer $\mathrm{HW}^{=}$, so it is an EO signature.
--
--   **Formalization Note.** Weight is $\sum_i \mathrm{toNat}(x_i)$, and appending uses `Fin.append`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Eq. (F.1) (K = (1/√2)[[1,1],[i,−i]]), Definition F.3.2 and the following paragraph ('The equivalence in Definition F.3.2 follows directly from K^T K = X. For U = K^{-1}M, U^T X U = M^T M'), and Eq. (F.7) with the following sentence ('The completed signature has even arity and central support, hence is EO'), pp.F-8, F-12–F-13 (PDF pp.26, 30–31).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix Complex

namespace FullHolant.Supplement

theorem lemma_F_3_3_eo_completion :
    (∀ c : ℂ, c * c = 1 / 2 →
      (c • !![(1 : ℂ), 1; I, -I])ᵀ * (c • !![(1 : ℂ), 1; I, -I]) = !![0, 1; 1, 0]) ∧
    (∀ K U M : Matrix (Fin 2) (Fin 2) ℂ, Kᵀ * K = !![0, 1; 1, 0] → K * U = M →
      Uᵀ * !![0, 1; 1, 0] * U = Mᵀ * M) ∧
    (∀ (k d : ℕ) (x : Fin k → Bool), (∑ i, (x i).toNat) = d → k ≤ 2 * d →
      2 * (∑ i, (Fin.append x (fun _ : Fin (2 * d - k) => false) i).toNat) = k + (2 * d - k)) ∧
    (∀ (k d : ℕ) (x : Fin k → Bool), (∑ i, (x i).toNat) = d → 2 * d < k →
      2 * (∑ i, (Fin.append x (fun _ : Fin (k - 2 * d) => true) i).toNat) = k + (k - 2 * d)) := by sorry

end FullHolant.Supplement
