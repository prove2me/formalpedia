-- Prove2me | Theorems.hex_cb.hex_90.Thm_FourCubes_Recovery_exists_good_order
-- name    : FourCubes.Recovery.exists_good_order
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:27:09.512797+00:00
-- url     : https://prove2.me/theorems/cb90aa40-8b14-5abe-8cf2-538603984e65
-- title:
--   Existence of a good cyclic order modulo three
-- statement:
--   Let $q=(x,y,z,w)\in\mathbb Z^4$ satisfy $x^3+y^3+z^3+w^3=0$, with not all four coordinates divisible by 3. The rotation is $\rho(x,y,z,w)=(x,z,w,y)$; $\rho^2(x,y,z,w)=(x,w,y,z)$. At least one of $q,\rho(q),\rho^2(q)$ satisfies GoodOrder as defined in the Ordered module. This permits the subsequent ratio recovery.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 2; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Ordered.lean#L81-L93

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered

set_option autoImplicit false

open FourCubes
open FourCubes.Recovery

theorem FourCubes.Recovery.exists_good_order (q : Quadruple ℤ) (h : q.cubeSum = 0)
    (hn : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w)) :
    GoodOrder q ∨ GoodOrder q.rotate ∨ GoodOrder q.rotate.rotate := by sorry
