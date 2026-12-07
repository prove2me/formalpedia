-- Prove2me | Theorems.hex_a3.hex_03.Thm_SignOpNorm_prop9_k1
-- name    : SignOpNorm.prop9_k1
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:24:33.001848+00:00
-- url     : https://prove2.me/theorems/a30339e6-07de-59b4-9c83-6501a619bda8
-- title:
--   Proposition 9: $|J(f)|\le(4-2\sqrt3)(a+b)$ for $f\in C^1$, equality only if $a=b=0$
-- statement:
--   Let $f\in C^1(I)$, $I=[-1,1]$, and $a,b\in\mathbb R$ with $|f(x)|\le a$ and $|f'(x)|\le b$ for all $x\in I$. Then, with $M=4-2\sqrt3$,
--   $$|J(f)|\le M\,(a+b),$$
--   and equality holds only if $a=b=0$.
--
--   The bounds $a,b$ are arbitrary (not necessarily the least ones). This is the upper bound and the non-attainment statement for $k=1$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Proposition 9 (k=1)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem prop9_k1 (f : ℝ → ℝ) (hf : IsCk 1 f) (a b : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b) :
    |J f| ≤ M * (a + b) ∧ (|J f| = M * (a + b) → a = 0 ∧ b = 0) := by sorry

end SignOpNorm
