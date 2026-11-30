-- Prove2me | Theorems.hex_9a.hex_c4.Thm_FullHolant_Supplement_lemma_F_6_25_zero_pairs
-- name    : FullHolant.Supplement.lemma_F_6_25_zero_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:06:39.275595+00:00
-- url     : https://prove2.me/theorems/9ac419f4-f1f3-580e-b3ed-37aea62f8fb7
-- title:
--   §F.6.6.2 — zero phase-contraction pairs are support equations, and $Z^{\mathrm{cyc}}_f$ is complete bipartite
-- statement:
--   Let $\tilde f$ be a signature of arity $n$ in Walsh coordinates and $N \ge 2$. For distinct variables $i, j$, the phase-kernel contraction (F.26) is
--   $$(\partial^{K^+(s)}_{ij}\tilde f)(y) = A(y) - s\,B(y), \qquad A(y) = \tilde f(00, y),\quad B(y) = \tilde f(11, y),$$
--   where $00$ and $11$ are the values of $(x_i, x_j)$ and $y$ the remaining coordinates.
--
--   1. **Edges are support equations.** $\partial^{K^+(s)}_{ij}\tilde f = 0$ for every $s \in \mu_N$ if and only if
--   $$\tilde f(x) \ne 0 \implies x_i + x_j = 1 .$$
--   Write $Z^{\mathrm{cyc}}_f$ for the graph of such pairs $\{i,j\}$.
--   2. **Even paths are not edges.** If $\tilde f \ne 0$ and $\{i,j\}, \{j,k\} \in Z^{\mathrm{cyc}}_f$, then $\{i,k\} \notin Z^{\mathrm{cyc}}_f$.
--   3. **Odd paths are edges.** If $\{i,j\}, \{j,k\}, \{k,l\} \in Z^{\mathrm{cyc}}_f$, then $\{i,l\} \in Z^{\mathrm{cyc}}_f$.
--
--   Items 2–3 say that every connected component of $Z^{\mathrm{cyc}}_f$ is complete bipartite, the starting point of the proof of Lemma F.6.25 that $Z^{\mathrm{cyc}}_f = \emptyset$ above arity four.
--
--   **Formalization Note.** Strings are `Fin n → Bool`. The contraction is written on full strings: $A$ and $B$ are $\tilde f$ evaluated after overwriting $x_i, x_j$ by $0,0$ and by $1,1$. Item 1 uses only the two phases $1$ and a primitive $N$-th root of unity, so $N \ge 2$ suffices.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.6.6.2 before Lemma F.6.25 ('Two phases in Equation (F.26) show that an edge is exactly the support equation f̃(x) ≠ 0 ⟹ x_i + x_j = 1. It follows that every connected component of Z^cyc_f is complete bipartite. An odd path forces unequal endpoint bits and hence supplies the corresponding edge. An even path forces equal bits and cannot also be a zero edge'), with the contraction formula (F.26), pp.F-47–F-48 (PDF pp.65–66).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_25_zero_pairs
    {n : ℕ} (N : ℕ) (hN : 2 ≤ N) (f : (Fin n → Bool) → ℂ) :
    (∀ i j : Fin n, i ≠ j →
      ((∀ s : ℂ, s ^ N = 1 → ∀ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) = 0) ↔
        (∀ x, f x ≠ 0 → x i ≠ x j))) ∧
    ((∃ x, f x ≠ 0) → ∀ i j k : Fin n,
      (∀ x, f x ≠ 0 → x i ≠ x j) → (∀ x, f x ≠ 0 → x j ≠ x k) → ¬ (∀ x, f x ≠ 0 → x i ≠ x k)) ∧
    (∀ i j k l : Fin n,
      (∀ x, f x ≠ 0 → x i ≠ x j) → (∀ x, f x ≠ 0 → x j ≠ x k) → (∀ x, f x ≠ 0 → x k ≠ x l) →
        (∀ x, f x ≠ 0 → x i ≠ x l)) := by sorry

end FullHolant.Supplement
