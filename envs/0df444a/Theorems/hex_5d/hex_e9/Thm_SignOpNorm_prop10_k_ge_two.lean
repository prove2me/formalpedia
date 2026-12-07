-- Prove2me | Theorems.hex_5d.hex_e9.Thm_SignOpNorm_prop10_k_ge_two
-- name    : SignOpNorm.prop10_k_ge_two
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:29:12.16848+00:00
-- url     : https://prove2.me/theorems/5de9d603-6cad-528e-84b8-2bd47d037cd6
-- title:
--   Proposition 10: $2|J(f)|\le a+b+c$ for $f\in C^2$, with equality case $f=\pm bx$
-- statement:
--   Let $f\in C^2(I)$, $I=[-1,1]$, and $a,b,c\in\mathbb R$ with $|f(x)|\le a$, $|f'(x)|\le b$ and $|f''(x)|\le c$ for all $x\in I$. Then
--   $$2\,|J(f)|\le a+b+c.$$
--   If equality holds, then $c=0$, $a=b$, and either $f(x)=bx$ for all $x\in I$ or $f(x)=-bx$ for all $x\in I$.
--
--   The bounds $a,b,c$ are arbitrary. This is the upper bound and the equality characterization for $k\ge2$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Proposition 10 (k>=2)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem prop10_k_ge_two (f : ℝ → ℝ) (hf : IsCk 2 f) (a b c : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) (hb : ∀ x ∈ I, |iderivI 1 f x| ≤ b)
    (hc : ∀ x ∈ I, |iderivI 2 f x| ≤ c) :
    2 * |J f| ≤ a + b + c ∧
    (2 * |J f| = a + b + c →
      c = 0 ∧ a = b ∧ ((∀ x ∈ I, f x = b * x) ∨ (∀ x ∈ I, f x = -b * x))) := by sorry

end SignOpNorm
