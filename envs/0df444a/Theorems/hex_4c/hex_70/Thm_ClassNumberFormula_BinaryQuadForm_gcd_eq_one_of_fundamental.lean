-- Prove2me | Theorems.hex_4c.hex_70.Thm_ClassNumberFormula_BinaryQuadForm_gcd_eq_one_of_fundamental
-- name    : ClassNumberFormula.BinaryQuadForm.gcd_eq_one_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.863808+00:00
-- url     : https://prove2.me/theorems/4c70fbe7-7de7-5dc1-b09f-46862bd4f236
-- title:
--   Forms of fundamental discriminant are primitive
-- statement:
--   A binary quadratic form whose discriminant is a fundamental discriminant
--   is automatically primitive: a prime dividing all three coefficients would have
--   its square dividing the discriminant, which the shape of a fundamental
--   discriminant forbids. Primitivity is what licenses the correspondence between
--   forms of discriminant $d$ and ideals of the *maximal* order of
--   $\mathbb{Q}(\sqrt{m})$, rather than a non-maximal order.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.gcd_eq_one_of_fundamental (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (f : BinaryQuadForm) (hf : f.disc = d) :
    Int.gcd (Int.gcd f.a f.b) f.c = 1 := by sorry

end ClassNumberFormula
