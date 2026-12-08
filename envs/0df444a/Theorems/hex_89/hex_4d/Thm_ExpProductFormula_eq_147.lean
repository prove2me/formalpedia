-- Prove2me | Theorems.hex_89.hex_4d.Thm_ExpProductFormula_eq_147
-- name    : ExpProductFormula.eq_147
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:18.471218+00:00
-- url     : https://prove2.me/theorems/894d5deb-c55e-57e4-a725-fc435da5822c
-- title:
--   Eq. (147): for A = −Δ/2 and B = V(q), [B, [A, B]] = (∇V(q))²
-- statement:
--   On $\mathbb R^d$, let $A=-\frac12\Delta$ and $B=V(q)$ (multiplication) (146). For twice continuously differentiable $V$ and $f$ and every $q$: $([B,[A,B]]f)(q)=(BABf-BBAf-ABBf+BABf)(q)=\|\nabla V(q)\|^2f(q)$.
--
--   Differences from the source:
--   - reading: A = −Δ/2, B = V as (unbounded) operators, [B,[A,B]] = (∇V)² → the identity applied to C² real functions f pointwise, for C² potentials V; reason: unbounded operators are outside the Banach-algebra reading; C² is the minimal regularity for every term; excluded: non-differentiable V or f
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (147), p. 18

import Mathlib
import Definitions.hex_8e.hex_78.Def_ExpProductFormula_Diffusion

set_option autoImplicit false

namespace ExpProductFormula

/-- Eq. (147) (arXiv:math-ph/0506007v1, p. 18). For the diffusion equation on `ℝ^d`,
`A = −(1/2)Δ` and `B = V(q)` (multiplication by the potential, Eq. (146)), and
`[B, [A, B]] = (∇V(q))²`: for every twice continuously differentiable potential `V` and function
`f` and every point `q`,
`([B,[A,B]] f)(q) = (BABf − BBAf − ABBf + BABf)(q) = ‖∇V(q)‖² f(q)`. -/
theorem eq_147 (d : ℕ) (V f : EuclideanSpace ℝ (Fin d) → ℝ) (hV : ContDiff ℝ 2 V)
    (hf : ContDiff ℝ 2 f) (q : EuclideanSpace ℝ (Fin d)) :
    (diffB V (diffA (diffB V f)) - diffB V (diffB V (diffA f)) - diffA (diffB V (diffB V f)) +
        diffB V (diffA (diffB V f))) q = ‖gradient V q‖ ^ 2 * f q := by sorry

end ExpProductFormula
