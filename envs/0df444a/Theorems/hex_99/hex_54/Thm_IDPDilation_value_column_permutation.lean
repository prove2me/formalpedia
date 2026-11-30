-- Prove2me | Theorems.hex_99.hex_54.Thm_IDPDilation_value_column_permutation
-- name    : IDPDilation.value_column_permutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:23:50.401131+00:00
-- url     : https://prove2.me/theorems/9954c0e0-18b5-5d88-8a7e-ab45be20456e
-- title:
--   Permuting the columns of $A$ together with the separable objective leaves the IP value function unchanged
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, let $f(x)=\sum_jf_j(x_j)$ be separable convex with $f_j:\mathbb R\to\mathbb R\cup\{\infty\}$, and let $\sigma$ be a permutation of the columns $[n]$. Let $A^\sigma$ be the matrix with columns $A^\sigma_{\cdot j}=A_{\cdot\sigma(j)}$ and $g(x)=\sum_jf_{\sigma(j)}(x_j)$. Then for all $r,z\in\mathbb Z^m$ and $M\in\mathbb Z_{\ge0}$,
--
--   $$\inf\{g(x):A^\sigma x=r+Mz,\ x\in\mathbb Z^n\}=\inf\{f(x):Ax=r+Mz,\ x\in\mathbb Z^n\}.$$
--
--   Thus value functions, and with them all convexity properties of value functions, do not depend on the order of the columns, as long as the separable objective is permuted along. This allows matrices such as $[A,I]$ to be regrouped into block-structured (e.g. $n$-fold) form.
--
--   **Formalization Note** $A^\sigma$ is `A.submatrix id σ`; $g$ is any `SepConvexExt` whose coordinate functions are those of $f$ permuted by $\sigma$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, value function h(z) = min{f(x) | Ax = r + Mz, x ∈ Z^n} (Section 2, p. 6, and (12) of Lemma 18, p. 20); used implicitly in the proof of Theorem 20 (Appendix C, p. 37), where the columns of [A, I] for an n-fold A are regrouped block by block to apply Corollary 12 and Proposition 7.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem value_column_permutation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f g : SepConvexExt n)
    (σ : Fin n ≃ Fin n) (hg : ∀ j x, g.coord j x = f.coord (σ j) x) (r : Fin m → ℤ) (M : ℕ)
    (z : Fin m → ℤ) :
    valueFn (A.submatrix id σ) g r M z = valueFn A f r M z := by sorry

end IDPDilation
