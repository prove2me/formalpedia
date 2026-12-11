-- Prove2me | Theorems.hex_c1.hex_82.Thm_FourCubes_Recovery_exists_lift
-- name    : FourCubes.Recovery.exists_lift
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:31:37.994289+00:00
-- url     : https://prove2.me/theorems/c182819e-b8f7-55c0-aa54-98e6df5b75c0
-- title:
--   Simultaneous integer lift of three Eisenstein norm pairs
-- statement:
--   Let $v=(a,b,c)\in\mathbb Z^3$ satisfy $\gcd(a,b,c)=1$, $h=a-b>0$ and $3\nmid h$. Given any integer $k$, there exists an eleven-parameter tuple $p$ whose recovery vector is exactly $v$, whose product of parameter norms is $\operatorname{content}(F(v))$, and whose scale coordinate equals $k$. This is the integer lift that absorbs the common factor before evaluating $G$.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 4; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/IntegerLift.lean#L104-L154

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm

set_option autoImplicit false

open FourCubes
open FourCubes.Recovery

theorem FourCubes.Recovery.exists_lift (v : Triple ℤ) (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) (k : ℤ) :
    ∃ P : Parameters ℤ, recoveryVector P=v ∧
      P.D=(cubic v).content ∧ P.k=k := by sorry
