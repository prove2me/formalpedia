-- Prove2me | Theorems.hex_6f.hex_fc.Thm_RamanujanLiftTower136_Tower_reduced_norm_trace_formulas
-- name    : RamanujanLiftTower136.Tower.reduced_norm_trace_formulas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:07.300956+00:00
-- url     : https://prove2.me/theorems/6ffc56fa-9ed2-5039-9236-b68278f3bb8b
-- title:
--   $\operatorname{nrd}(x)=x_0^2+x_1^2+3x_2^2+3x_3^2$ in $(-1,-3)$: trace, multiplicativity, inverse
-- statement:
--   This formalizes the formulas (3.5)–(3.6) for the quaternion algebra $D=(-1,-3)$, whose basis $1,i,j,k$ satisfies $i^2=-1$, $j^2=-3$ and $ij=-ji=k$. They hold over any commutative coefficient ring.
--
--   For $x=x_0+x_1i+x_2j+x_3k$, the conjugate is $\bar x=x_0-x_1i-x_2j-x_3k$.
--
--   1. **Reduced norm and trace.**
--   $$\operatorname{nrd}(x)=x\bar x=x_0^2+x_1^2+3x_2^2+3x_3^2,\qquad \operatorname{trd}(x)=x+\bar x=2x_0 .$$
--   Both are scalars, i.e. their $i,j,k$-components vanish.
--
--   2. **Multiplicativity.**
--   $$\operatorname{nrd}(xy)=\operatorname{nrd}(x)\operatorname{nrd}(y).$$
--
--   3. **Inverse.** Over a field, if $\operatorname{nrd}(x)\ne0$, then
--   $$x^{-1}=\bar x/\operatorname{nrd}(x),\qquad\text{that is,}\qquad x\cdot\big(\operatorname{nrd}(x)^{-1}\bar x\big)=1 .$$
--
--   **Formalization Note** The algebra is Mathlib's `ℍ[R, -1, -3]`, and the conjugate is `star`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.4, equations (3.5)-(3.6): 'Its reduced trace is trd(x) = x + x̄ = 2x0, and its reduced norm is nrd(x) = x x̄ = x0^2 + x1^2 + 3x2^2 + 3x3^2 ∈ F. This norm is multiplicative, and x^{-1} = x̄/nrd(x) for x ≠ 0.'

import Mathlib
open Quaternion

theorem RamanujanLiftTower136.Tower.reduced_norm_trace_formulas :
    (∀ {R : Type} [CommRing R] (x : ℍ[R, -1, -3]),
      (x * star x).re = x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ∧
      (x * star x).imI = 0 ∧ (x * star x).imJ = 0 ∧ (x * star x).imK = 0 ∧
      (x + star x).re = 2 * x.re ∧ (x + star x).imI = 0 ∧ (x + star x).imJ = 0 ∧
      (x + star x).imK = 0) ∧
    (∀ {R : Type} [CommRing R] (x y : ℍ[R, -1, -3]),
      (x * y).re ^ 2 + (x * y).imI ^ 2 + 3 * (x * y).imJ ^ 2 + 3 * (x * y).imK ^ 2 =
        (x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2) *
          (y.re ^ 2 + y.imI ^ 2 + 3 * y.imJ ^ 2 + 3 * y.imK ^ 2)) ∧
    (∀ {K : Type} [Field K] (x : ℍ[K, -1, -3]),
      x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ≠ 0 →
      x * ((x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2)⁻¹ • star x) = 1) := by sorry
