-- Prove2me | Theorems.hex_81.hex_99.Thm_WeilConjectures_CurveTrace_Twist_twistedField_curve
-- name    : WeilConjectures.CurveTrace.Twist.twistedField_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:53:20.403401+00:00
-- url     : https://prove2.me/theorems/81993607-ee06-5e95-a121-fbd4588e4384
-- title:
--   Under the hypotheses stated below, the fixed field of an automorphism of finite order of a function field of a curve over a finite field is again a function field of a curve
-- statement:
--   Let $k$ be a finite field, $F_0$ a field that is a $k$-algebra satisfying `IsCurveOver k F₀`, $p$ a prime number such that $F_0$ and $k$ have characteristic $p$, and $m$, $o$ natural numbers with $o>0$, $m>0$ and $|k|=(p^m)^o$. Let $\gamma$ be a ring automorphism of $F_0$ such that $\gamma^o=1$ and $\gamma(a)^{p^m}=a$ for every $a\in k$ (viewed in $F_0$). Suppose that $F_0$ is generated as a field over $k$ by a finite set.
--
--   Then, for the algebra structure `twistedAlgebra p m γ hγk` of the fixed field `twistedField γ` of $\gamma$ over `smallConstants p m` (the subfield of the elements $a$ of $k$ with $a^{p^m}=a$), the fixed field satisfies `IsCurveOver` over `smallConstants p m`, and it is generated as a field over `smallConstants p m` by a finite set.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_cd.hex_fb.Def_WeilConjectures_CurveTrace_TwistRootDescent
set_option autoImplicit false

set_option autoImplicit false
open IntermediateField AlgebraicCurve
open WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type} {F₀ : Type u} [Field k] [Fintype k] [Field F₀] [Algebra k F₀]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)
variable [CharP k p]
include hcard ho hm hγo hγk

theorem WeilConjectures.CurveTrace.Twist.twistedField_curve [IsCurveOver k F₀]
    (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤) :
    letI := WeilConjectures.CurveTrace.Twist.twistedAlgebra p m γ hγk
    IsCurveOver (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (WeilConjectures.CurveTrace.Twist.twistedField γ) ∧
      ∃ s : Finset (WeilConjectures.CurveTrace.Twist.twistedField γ),
        adjoin (WeilConjectures.CurveTrace.Twist.smallConstants p m (k := k)) (s : Set (WeilConjectures.CurveTrace.Twist.twistedField γ)) = ⊤ := by sorry
