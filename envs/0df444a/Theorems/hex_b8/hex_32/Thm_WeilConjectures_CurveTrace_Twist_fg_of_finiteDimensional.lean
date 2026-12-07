-- Prove2me | Theorems.hex_b8.hex_32.Thm_WeilConjectures_CurveTrace_Twist_fg_of_finiteDimensional
-- name    : WeilConjectures.CurveTrace.Twist.fg_of_finiteDimensional
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:57:16.233591+00:00
-- url     : https://prove2.me/theorems/b83299b4-117b-5b3a-8d9b-1510c5d2d910
-- title:
--   If a field extension $L/E$ is finitely generated and $L$ is finite-dimensional over an intermediate field $M$, then $M$ is finitely generated over $E$
-- statement:
--   Let $E$ and $L$ be fields with $L$ an $E$-algebra, and $M$ an intermediate field of $L/E$ such that $L$ is finite-dimensional over $M$. Suppose the top intermediate field, that is $L$ itself, is finitely generated over $E$ as an intermediate field (`FG`).
--
--   Then $M$ is finitely generated over $E$ as an intermediate field.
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
set_option autoImplicit false

set_option autoImplicit false
open IntermediateField AlgebraicCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

theorem WeilConjectures.CurveTrace.Twist.fg_of_finiteDimensional {E L : Type*} [Field E] [Field L] [Algebra E L]
    (M : IntermediateField E L) [FiniteDimensional M L]
    (ht : (⊤ : IntermediateField E L).FG) : M.FG := by sorry
