-- Prove2me | Theorems.hex_5d.hex_40.Thm_ClassNumberFormula_BinaryQuadForm_formIdeal_absNorm
-- name    : ClassNumberFormula.BinaryQuadForm.formIdeal_absNorm
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.749221+00:00
-- url     : https://prove2.me/theorems/5d403401-11ff-5259-8a44-1fbdfa7c42a6
-- title:
--   The norm of the ideal of a form is $|a|$
-- statement:
--   The ideal norm of $I(f) = a\mathbb{Z} + \beta\mathbb{Z}$ is $|a|$: the
--   transition matrix from the integral basis $(1, \omega)$ to the basis
--   $(a, \beta)$ of $I(f)$ is upper triangular with diagonal $(a, 1)$, so the
--   index $[\mathcal{O}_K : I(f)]$ is $|a|$.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.formIdeal_absNorm (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) :
    (f.formIdeal m hf).absNorm = f.a.natAbs := by sorry

end ClassNumberFormula
