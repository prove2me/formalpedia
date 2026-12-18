-- Prove2me | Theorems.hex_5b.hex_45.Thm_TransvCZAlmostGood_lemma_4_4
-- name    : TransvCZAlmostGood.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:17.788482+00:00
-- url     : https://prove2.me/theorems/5b45b349-1bff-5a69-8359-217197def9fb
-- title:
--   Lemma 4.4 — three-dimensional tensor Vandermonde independence under (4.36)
-- statement:
--   Let $\mathbb F_q$ be a finite field of characteristic $2$ with $q>2^{n^3}$ and $m\ge0$. There exist evaluation sets $\{x_a\},\{y_b\},\{z_c\}$ (distinct points) such that for every $M\subseteq[n]^3$ satisfying
--   $$2\big((\Delta-1)+D_2\big)+D_3\le m-1,\qquad D_2=\min\{d:\tbinom{d+1}{2}\ge\Sigma\},\ D_3=\min\{d:\tbinom{d+2}{3}\ge|M|\},\tag{4.36}$$
--   ($\Delta$ the maximal line size, $\Sigma$ the maximal slice size of $M$) the evaluation map on $C_1\otimes C_2\otimes C_3$ is surjective onto $\mathbb F_q^M$; equivalently the vectors $(1,\dots,x_a^{m-1})\otimes(1,\dots,y_b^{m-1})\otimes(1,\dots,z_c^{m-1})$, $(a,b,c)\in M$, are linearly independent.
--
--   Differences from the source:
--   - encoding: evaluation sets {x_a}, {y_b}, {z_c} → x 0, x 1, x 2 (injective maps Fin n → F), grid points Fin 3 → Fin n; reason: notation only
--   - encoding: D_2, D_3 = min over d ∈ ℤ → minimum over d ∈ ℕ; reason: d is a polynomial degree; over ℤ the minimum does not exist when |M| = 0
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Lemma 4.4, eqs. (4.36)–(4.38), p. 21

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open Classical in
/-- Lemma 4.4: for `q > 2^{n^3}` there are evaluation sets `x_0, x_1, x_2` such that for every
`M ⊆ [n]^3` satisfying (4.36) the evaluation map of the tensor RS code is surjective onto `F^M`;
equivalently the tensors `(1, …, x_a^{m-1}) ⊗ (1, …, y_b^{m-1}) ⊗ (1, …, z_c^{m-1})`,
`(a, b, c) ∈ M`, are independent. -/
theorem lemma_4_4 {F : Type} [Field F] [Fintype F] [CharP F 2] (n m : ℕ)
    (hq : 2 ^ (n ^ 3) < Fintype.card F) :
    ∃ x : Fin 3 → Fin n → F, (∀ j, Function.Injective (x j)) ∧
      ∀ M : Set (Fin 3 → Fin n), Cond436 m M →
        (∀ v : (Fin 3 → Fin n) → F, ∃ c : (Fin 3 → Fin m) → F, ∀ p ∈ M, tensorEval x c p = v p) ∧
        LinearIndependent F
          (fun p : M => fun i : Fin 3 → Fin m => ∏ j, x j (p.1 j) ^ (i j : ℕ)) := by sorry

end TransvCZAlmostGood
