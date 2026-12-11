-- Prove2me | Theorems.hex_bf.hex_56.Thm_FourCubes_Eisenstein_exists_norm_direction
-- name    : FourCubes.Eisenstein.exists_norm_direction
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:22:53.610797+00:00
-- url     : https://prove2.me/theorems/bf5602a5-9e93-5298-9c28-3aedf4e8d988
-- title:
--   Eisenstein norm-direction lemma for arbitrary positive modulus
-- statement:
--   Write $N(r,s)=r^2+rs+s^2$. For integers $d,m,n$ with $d>0$, $d\mid N(m,n)$ and $\gcd(d,m,n)=1$, there exist integers $r,s,t$ such that $$N(r,s)=d,\quad d\mid m-tr,\quad d\mid n-ts,\quad \gcd(d,s)=1.$$ The result applies to composite moduli and prime powers, not merely primes. It provides the norm pairs used in the lift.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 4, norm-direction lemma; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/EisensteinNorm.lean#L205-L247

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
open FourCubes.Eisenstein

theorem FourCubes.Eisenstein.exists_norm_direction {d m n : ℤ} (hd : 0 < d)
    (hdiv : d ∣ norm m n) (hprim : igcd3 d m n = 1) :
    ∃ r s t : ℤ, norm r s = d ∧ d ∣ m-t*r ∧ d ∣ n-t*s ∧ IsCoprime d s := by sorry
