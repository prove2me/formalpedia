-- Prove2me | Theorems.hex_b7.hex_4a.Thm_IDPDilation_block_optimal_separable
-- name    : IDPDilation.block_optimal_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:13.190135+00:00
-- url     : https://prove2.me/theorems/b74aa943-cceb-5208-af28-a70662cfce48
-- title:
--   Optimal solutions of a block-diagonal integer program are concatenations of blockwise optimal solutions
-- statement:
--   Let $A=\begin{pmatrix}A_1&0\\0&A_2\end{pmatrix}$ with $A_k\in\mathbb Z^{m_k\times n_k}$, and let $f(x_1,x_2)=f_1(x_1)+f_2(x_2)$, where $f_1,f_2$ are separable convex with values in $\mathbb R\cup\{+\infty\}$. Let $b_k\in\mathbb Z^{m_k}$ and let $x_k\in\mathbb Z^{n_k}$ be feasible for its block, i.e. $A_kx_k=b_k$, with finite objective value $f_k(x_k)<\infty$ for $k=1,2$. Then
--
--   $$(x_1,x_2)\in\arg\min\{f(x):Ax=(b_1,b_2),\ x\in\mathbb Z^{n_1+n_2}\}$$
--
--   if and only if
--
--   $$x_k\in\arg\min\{f_k(y):A_ky=b_k,\ y\in\mathbb Z^{n_k}\}\qquad\text{for both }k=1,2 .$$
--
--   Applied repeatedly, this justifies the step in the proof of Theorem 2 of [Lig26] where a subproblem (13) with block-diagonal constraint matrix $\mathrm{diag}([D_1,I],\dots,[D_n,I])$ is solved by solving the $n$ block subproblems independently and concatenating the results. It is the solution-level companion of `IDPDilation.block_value_separable`.
--
--   **Formalization Note** The objectives are `FourBlockIP.FPT.SepConvexExt` (values in `EReal`, never $-\infty$). The block structure is given entrywise via `Fin.castAdd`/`Fin.natAdd`, and vectors are concatenated with `Fin.append`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, p. 22, proof of Theorem 2 (two-stage stochastic IP): 'An optimal solution to a subproblem of the form (13) can be found by independently solving the n subproblems corresponding to the diagonal t × (s + t) blocks [Di, I].'

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem block_optimal_separable {m1 m2 n1 n2 : ℕ}
    (A1 : Matrix (Fin m1) (Fin n1) ℤ) (A2 : Matrix (Fin m2) (Fin n2) ℤ)
    (A : Matrix (Fin (m1 + m2)) (Fin (n1 + n2)) ℤ)
    (hA11 : ∀ i j, A (Fin.castAdd m2 i) (Fin.castAdd n2 j) = A1 i j)
    (hA12 : ∀ i j, A (Fin.castAdd m2 i) (Fin.natAdd n1 j) = 0)
    (hA21 : ∀ i j, A (Fin.natAdd m1 i) (Fin.castAdd n2 j) = 0)
    (hA22 : ∀ i j, A (Fin.natAdd m1 i) (Fin.natAdd n1 j) = A2 i j)
    (f1 : SepConvexExt n1) (f2 : SepConvexExt n2) (f : SepConvexExt (n1 + n2))
    (hf1 : ∀ j, f.coord (Fin.castAdd n2 j) = f1.coord j)
    (hf2 : ∀ j, f.coord (Fin.natAdd n1 j) = f2.coord j)
    (b1 : Fin m1 → ℤ) (b2 : Fin m2 → ℤ) (x1 : Fin n1 → ℤ) (x2 : Fin n2 → ℤ)
    (hx1 : (fun i => ∑ j, A1 i j * x1 j) = b1) (hx2 : (fun i => ∑ j, A2 i j * x2 j) = b2)
    (hfin1 : f1.eval (castVec x1) ≠ ⊤) (hfin2 : f2.eval (castVec x2) ≠ ⊤) :
    (∀ x : Fin (n1 + n2) → ℤ, (fun i => ∑ j, A i j * x j) = Fin.append b1 b2 →
        f.eval (castVec (Fin.append x1 x2)) ≤ f.eval (castVec x)) ↔
      ((∀ y : Fin n1 → ℤ, (fun i => ∑ j, A1 i j * y j) = b1 →
          f1.eval (castVec x1) ≤ f1.eval (castVec y)) ∧
        ∀ y : Fin n2 → ℤ, (fun i => ∑ j, A2 i j * y j) = b2 →
          f2.eval (castVec x2) ≤ f2.eval (castVec y)) := by sorry

end IDPDilation
