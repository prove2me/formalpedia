-- Prove2me | Theorems.hex_c3.hex_13.Thm_FourCubes_ordered_four_cube_equation
-- name    : FourCubes.ordered_four_cube_equation
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:33:58.680728+00:00
-- url     : https://prove2.me/theorems/c3137528-3a42-5a82-b126-f5d6443b3d83
-- title:
--   Complete integer polynomial parametrization of the four-cube equation
-- statement:
--   Let $G:\mathbb Z^{11}\to\mathbb Z^4$ denote the concrete map formula in the linked definition module, with integer parameters $(u,v,n,r_1,s_1,r_2,s_2,r_3,s_3,t,k)$ as in equations (1)–(2) of the preprint. All eleven inputs are unrestricted. The rotation is $\rho(x,y,z,w)=(x,z,w,y)$; $\rho^2(x,y,z,w)=(x,w,y,z)$. For every ordered integer quadruple $x$, $$\sum_{i=1}^4x_i^3=0\ \Longleftrightarrow\ \exists p\in\mathbb Z^{11}:\ x=G(p)\lor x=\rho(G(p))\lor x=\rho^2(G(p)).$$ This answers the finite integer polynomial cover question of Vaserstein (2010), Example 11, for this concrete map. It includes all signs, zero coordinates and all integer scales. Neither a minimum number of maps nor a minimum number of parameters is asserted.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 1, main theorem; Section 5; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Coverage.lean#L145-L151

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_b1.hex_91.Def_FourCubes_Ordered
import Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm

set_option autoImplicit false

open FourCubes

theorem FourCubes.ordered_four_cube_equation (x : Quadruple ℤ) :
    x.cubeSum=0 ↔ ∃ P : Parameters ℤ,
      formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x := by sorry
