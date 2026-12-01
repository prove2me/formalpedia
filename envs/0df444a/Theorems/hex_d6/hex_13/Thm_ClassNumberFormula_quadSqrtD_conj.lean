-- Prove2me | Theorems.hex_d6.hex_13.Thm_ClassNumberFormula_quadSqrtD_conj
-- name    : ClassNumberFormula.quadSqrtD_conj
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:46.255158+00:00
-- url     : https://prove2.me/theorems/d613c319-36cb-5eef-abae-f9bd47b26a5d
-- title:
--   Conjugation negates $\sqrt{d}$
-- statement:
--   Any automorphism of the model $K = \mathbb{Q}(\sqrt{m})$ that negates
--   $\sqrt{m}$ also negates $\sqrt{d}$, where $d = \mathrm{quadDisc}\, m$: in
--   both cases ($d = m$ and $d = 4m$) the element $\sqrt{d}$ is $\sqrt{m}$ or
--   twice it.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem quadSqrtD_conj (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) (hσ : σ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :
    σ (quadSqrtD m) = -quadSqrtD m := by sorry

end ClassNumberFormula
