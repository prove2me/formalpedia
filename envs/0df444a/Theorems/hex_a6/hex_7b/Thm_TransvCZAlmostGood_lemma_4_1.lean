-- Prove2me | Theorems.hex_a6.hex_7b.Thm_TransvCZAlmostGood_lemma_4_1
-- name    : TransvCZAlmostGood.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:05.987228+00:00
-- url     : https://prove2.me/theorems/a67bab80-1a16-57fa-9a44-469c9e7303dd
-- title:
--   Lemma 4.1 — two-dimensional tensor Vandermonde independence under (4.2)
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $2$ with $q>2^{n^2}$ and let $m\ge0$. There exist evaluation sets $\{y_1,\dots,y_n\}$ and $\{z_1,\dots,z_n\}$ (distinct points) such that for every $M\subseteq[n]^2$ satisfying
--   $$(\Delta(M)-1)+D_2\le m-1,\qquad D_2=\min\{d:\tbinom{d+1}{2}\ge|M|\},\tag{4.2}$$
--   the evaluation map of $C_2\otimes C_3$ (polynomials of degree at most $m-1$ in each variable) is surjective onto $\mathbb F_q^M$; equivalently the vectors
--   $$(1,\dots,y_b^{m-1})\otimes(1,\dots,z_c^{m-1}),\qquad(b,c)\in M,$$
--   are linearly independent. Here $\Delta(M)$ is the maximal size of $M\cap\ell$ over lines $\ell$ of $[n]^2$.
--
--   This is the two-dimensional independence on which the extendability results of Section 4.1 rest.
--
--   Differences from the source:
--   - encoding: evaluation sets {y_b}, {z_c} and the codes C_2 ⊗ C_3 → x 0 = y, x 1 = z (injective maps Fin n → F) and grid points Fin 2 → Fin n; reason: index shift only (Corollary 4.3 calls the same codes C_1, C_2)
--   - encoding: D_2, D_3 = min over d ∈ ℤ → minimum over d ∈ ℕ; reason: d is a polynomial degree; over ℤ the minimum does not exist when |M| = 0
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.1, eqs. (4.2)–(4.3), p. 17

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open Classical in
/-- Lemma 4.1: for `q > 2^{n^2}` there are evaluation sets `y = x_0`, `z = x_1` such that for every
`M ⊆ [n]^2` satisfying (4.2) the evaluation map of the tensor RS code is surjective onto `F^M`;
equivalently the tensors `(1, …, y_b^{m-1}) ⊗ (1, …, z_c^{m-1})`, `(b, c) ∈ M`, are independent. -/
theorem lemma_4_1 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (hq : 2 ^ (n ^ 2) < Fintype.card F) :
    ∃ x : Fin 2 → Fin n → F, (∀ j, Function.Injective (x j)) ∧
      ∀ M : Set (Fin 2 → Fin n), Cond42 m M →
        (∀ v : (Fin 2 → Fin n) → F, ∃ c : (Fin 2 → Fin m) → F, ∀ p ∈ M, tensorEval x c p = v p) ∧
        LinearIndependent F
          (fun p : M => fun i : Fin 2 → Fin m => ∏ j, x j (p.1 j) ^ (i j : ℕ)) := by sorry

end TransvCZAlmostGood
