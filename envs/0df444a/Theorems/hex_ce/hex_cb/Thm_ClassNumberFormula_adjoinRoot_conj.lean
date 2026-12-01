-- Prove2me | Theorems.hex_ce.hex_cb.Thm_ClassNumberFormula_adjoinRoot_conj
-- name    : ClassNumberFormula.adjoinRoot_conj
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.811265+00:00
-- url     : https://prove2.me/theorems/cecb5f49-24f4-552c-a2ba-c6d8e019e839
-- title:
--   Conjugation of the quadratic model, and the norm as $z \bar z$
-- statement:
--   The model $K = \mathbb{Q}(\sqrt{m})$ has a nontrivial automorphism
--   $\sigma$ sending $\sqrt{m}$ to $-\sqrt{m}$ — conjugation — and in degree two
--   the norm of an element is $N(z) = z\,\sigma(z)$. Conjugation is the symmetry
--   of the model that the whole correspondence is equivariant for.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem adjoinRoot_conj (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∃ σ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), σ (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ∧
      ∀ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), (Algebra.norm ℚ z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = z * σ z := by sorry

end ClassNumberFormula
