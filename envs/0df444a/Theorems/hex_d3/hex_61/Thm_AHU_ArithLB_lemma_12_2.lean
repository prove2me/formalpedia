-- Prove2me | Theorems.hex_d3.hex_61.Thm_AHU_ArithLB_lemma_12_2
-- name    : AHU.ArithLB.lemma_12_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:35.544276+00:00
-- url     : https://prove2.me/theorems/d361488a-7f6b-5bab-943d-315acace55fb
-- title:
--   Lemma 12.2 — more than $r$ polynomials in $r$ variables satisfy a nontrivial polynomial relation
-- statement:
--   Let $F$ be a field and $p_1,\dots,p_n\in F[x_1,\dots,x_r]$. If $n>r$, there is a nonzero polynomial $g\in F[y_1,\dots,y_n]$ such that $g(p_1,\dots,p_n)=0$ in $F[x_1,\dots,x_r]$.
--
--   Differences from the source:
--   - generalization: $g(p_1,\dots,p_n)$ "identically zero as a function of the $x_i$'s" → $g(p_1,\dots,p_n)$ is the zero polynomial; reason: the zero polynomial is zero as a function, so the Lean conclusion implies the source's (over an infinite field the two agree); the source's proof produces the zero polynomial.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 12.2, p. 442

import Mathlib

open MvPolynomial

namespace AHU.ArithLB

/-- **Lemma 12.2** (Aho–Hopcroft–Ullman 1974, p. 442). Let `p_1, …, p_n` be `n` polynomials in
`x_1, …, x_r` over the field `F`. If `n > r`, there is a polynomial `g` in `n` variables whose
coefficients are not all zero such that `g(p_1, …, p_n)` is identically zero (as a polynomial,
hence as a function of the `x_i`). -/
theorem lemma_12_2 {F : Type*} [Field F] {n r : ℕ} (p : Fin n → MvPolynomial (Fin r) F)
    (h : r < n) :
    ∃ g : MvPolynomial (Fin n) F, g ≠ 0 ∧ aeval p g = 0 := by sorry
