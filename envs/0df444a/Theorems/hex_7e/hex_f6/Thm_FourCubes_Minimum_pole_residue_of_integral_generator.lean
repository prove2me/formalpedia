-- Prove2me | Theorems.hex_7e.hex_f6.Thm_FourCubes_Minimum_pole_residue_of_integral_generator
-- name    : FourCubes.Minimum.pole_residue_of_integral_generator
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:01:14.189688+00:00
-- url     : https://prove2.me/theorems/7ef6fbc1-89cb-538a-b266-7e2aede5f49b
-- title:
--   A prime residue witnessing a pole at an integral generator
-- statement:
--   Let α be integral over Z in a characteristic-zero field. Let den,num,target and two inverse witnesses be integral polynomials, with den(α)=0 and the products num(α)numInv(α)=n and target(α)targetInv(α)=h. Assume m≠0 and n,h divide m. There exist an integer s and prime p not dividing m such that p divides den(s) but divides neither num(s) nor target(s).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPoleGenerator.lean#L9-L50

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Theorems.hex_6f.hex_c3.Thm_FourCubes_Minimum_schur_nonunit_quotient

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial

/-- At an integral algebraic generator, a zero denominator and scaled
inverse witnesses give integral polynomial certificates. Schur then
selects a residue at which the pole excludes an integer inverse. -/
theorem pole_residue_of_integral_generator {K : Type*} [Field K] [CharZero K]
    (alpha : K) (ha : IsIntegral ℤ alpha)
    (den num target numInv targetInv : ℤ[X])
    (m n h : ℤ) (hm : m ≠ 0)
    (hn : n ∣ m) (hh : h ∣ m)
    (hd : aeval alpha den = 0)
    (hu : aeval alpha num * aeval alpha numInv = (n : K))
    (hv : aeval alpha target * aeval alpha targetInv = (h : K)) :
    ∃ s : ℤ, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval s ∧
      (¬ (p : ℤ) ∣ num.eval s) ∧ (¬ (p : ℤ) ∣ target.eval s) := by sorry



end FourCubes.Minimum
