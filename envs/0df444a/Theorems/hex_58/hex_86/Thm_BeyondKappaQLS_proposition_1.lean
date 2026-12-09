-- Prove2me | Theorems.hex_58.hex_86.Thm_BeyondKappaQLS_proposition_1
-- name    : BeyondKappaQLS.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:08.541451+00:00
-- url     : https://prove2.me/theorems/58868ae9-edeb-548c-936a-b0eeb15cadf3
-- title:
--   Proposition 1 (equivalent definitions of the generalized inverse $f^+$)
-- statement:
--   Let $f:\mathbb R\to\mathbb R$ be non-decreasing and let $\inf_xf(x)<y<\sup_xf(x)$. Let $g:\mathbb R\to\mathbb R$ satisfy $f(x-)\le g(x)\le f(x+)$ for all $x$. Then $f^+(y)$ (Definition 1) is a real number $q$ and equals each of
--   (a) $\sup\{x: f(x)\le y\}$, (b) $\sup\{x: g(x)\le y\}$, (c) $\inf\{x: f(x)>y\}$, (d) $\inf\{x: g(x)>y\}$.
--   The supremum in Definition 1 is attained: $q$ is the largest $y$-quantile, and (36) $f(q-)\le y\le f(q+)$.
--
--   Differences from the source:
--   - encoding: inf_x f(x) < y < sup_x f(x) → ∃ x, f x < y and ∃ x, y < f x; reason: the same condition, with sup f possibly +∞
--   - encoding: the quantities (a)-(d) all equal f⁺(y), which is finite → ∃ q : ℝ with f⁺(y) = q in EReal, q the least upper bound (IsLUB) of the sets in (a), (b) and the greatest lower bound (IsGLB) of the sets in (c), (d); reason: IsLUB/IsGLB is the real sup/inf of a nonempty bounded set without junk values
--   - encoding: the supremum in Definition 1 is attained → q is the greatest element (IsGreatest) of the set of y-quantiles; reason: the same statement
--   - encoding: f(x−), f(x+) → Function.leftLim f x, Function.rightLim f x; reason: for monotone f : ℝ → ℝ these are the one-sided limits of Eq. (35)
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Proposition 1, p. 16

import Mathlib
import Definitions.hex_a2.hex_7c.Def_BeyondKappaQLS_GenInverse

set_option autoImplicit false

namespace BeyondKappaQLS

/-- **Proposition 1** (equivalent definitions of `f⁺`, arXiv:2607.07691v2, p. 16). Let
`f : ℝ → ℝ` be non-decreasing, let `inf_x f(x) < y < sup_x f(x)`, and let `g : ℝ → ℝ` satisfy
`f(x−) ≤ g(x) ≤ f(x+)` for all `x`. Then `f⁺(y)` is a real number `q` which is
(a) the supremum of `{x : f(x) ≤ y}`, (b) the supremum of `{x : g(x) ≤ y}`,
(c) the infimum of `{x : f(x) > y}`, (d) the infimum of `{x : g(x) > y}`;
the supremum in Definition 1 is attained (`q` is the largest `y`-quantile), and (36)
`f(q−) ≤ y ≤ f(q+)`. -/
theorem proposition_1 (f g : ℝ → ℝ) (hf : Monotone f) (y : ℝ)
    (hlow : ∃ x, f x < y) (hup : ∃ x, y < f x)
    (hg : ∀ x, Function.leftLim f x ≤ g x ∧ g x ≤ Function.rightLim f x) :
    ∃ q : ℝ, genInv f y = (q : EReal) ∧
      IsLUB {x : ℝ | f x ≤ y} q ∧ IsLUB {x : ℝ | g x ≤ y} q ∧
      IsGLB {x : ℝ | y < f x} q ∧ IsGLB {x : ℝ | y < g x} q ∧
      IsGreatest {x : ℝ | IsQuantile f y x} q ∧
      Function.leftLim f q ≤ y ∧ y ≤ Function.rightLim f q := by sorry

end BeyondKappaQLS
