-- Prove2me | Theorems.hex_5e.hex_76.Thm_IntegerBoxSieve_EliminationCertificate_eval_eliminant_of_common_zero
-- name    : IntegerBoxSieve.EliminationCertificate.eval_eliminant_of_common_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:18:59.492803+00:00
-- url     : https://prove2.me/theorems/5e7622c7-a38f-5fd7-a62d-2e253c1bd156
-- title:
--   An eliminant vanishes at the base of a common zero
-- statement:
--   Given an integral elimination certificate C for H, a ring map Z→R, and a point (t,u+c t) where all coefficient-specialized H_i vanish, the coefficient-specialized eliminant vanishes at u.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CoprimeEliminationCertificate.lean#L56-L78

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial





/-- A common zero above the base point `u` forces the eliminant to
vanish there. This works over any specialization of the coefficients. -/
theorem EliminationCertificate.eval_eliminant_of_common_zero {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) {R : Type*} [CommRing R]
    (g : ℤ →+* R) (u : Fin n → R) (t : R)
    (h : ∀ i, (map g (H i)).eval (Fin.cases t (fun j => u j + g (C₀.direction j)*t)) = 0) :
    (map g C₀.eliminant).eval u = 0 := by sorry





end IntegerBoxSieve
