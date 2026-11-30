-- Prove2me | Theorems.hex_93.hex_d1.Thm_ClassNumberFormula_conductor_kronecker_eq_natAbs_of_fundamental
-- name    : ClassNumberFormula.conductor_kronecker_eq_natAbs_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T13:50:18.358142+00:00
-- url     : https://prove2.me/theorems/93d1cc39-f15c-5e85-bb19-5f1badd73732
-- title:
--   Kronecker character of a fundamental discriminant has conductor |d|
-- statement:
--   Let $d$ be a fundamental discriminant with $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ agreeing with the Kronecker symbol $\bigl(\frac{d}{\cdot}\bigr)$. Then the conductor of $\chi$ equals $|d|$:
--
--   $$
--   \mathfrak f(\chi)=|d|.
--   $$
--
--   In particular $\chi$ is the primitive real character attached to $d$, hence nonprincipal.
--
--   **Formalization Note** Uses platform `IsFundamentalDiscriminant` and Mathlib `DirichletCharacter.conductor`.
-- source:
--   CNF e10; hexagon:2611.01108v1; Mathlib DirichletCharacter.eq_one_iff_conductor_eq_one

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem conductor_kronecker_eq_natAbs_of_fundamental (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    DirichletCharacter.conductor χ = d.natAbs := by sorry

end ClassNumberFormula
