-- Prove2me | Theorems.hex_cd.hex_d9.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_formIdeal
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_formIdeal
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:23.168653+00:00
-- url     : https://prove2.me/theorems/cdd9501c-bd72-5729-bb14-1cef008dfe38
-- title:
--   Round trip: the form of the ideal of a form is the form
-- statement:
--   Starting from a form $f$ with $a > 0$, forming its ideal $I(f)$, and
--   reading off the form of the canonical oriented basis $(a, \beta)$ of $I(f)$
--   returns $f$ itself: the three coefficients are $N(a)/|a| = a$, the polarised
--   norm term $a(\beta + \bar\beta)/a = b$, and $N(\beta)/a = ac/a = c$. This
--   is one of the two round trips of the forms–classes correspondence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_formIdeal (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : 0 < f.a)
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2 else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))
    (e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf))
    (he0 : ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (f.a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))
    (he1 : ((e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = f.beta m)
    (he : BinaryQuadForm.OrientedBasis m b e) :
    BinaryQuadForm.ofIdealBasis m e = f := by sorry

end ClassNumberFormula
