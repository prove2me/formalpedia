-- Prove2me | Theorems.hex_cc.hex_9e.Thm_ClassNumberFormula_BinaryQuadForm_beta_eq
-- name    : ClassNumberFormula.BinaryQuadForm.beta_eq
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.434814+00:00
-- url     : https://prove2.me/theorems/cc9e934e-6c13-5ece-baa2-8ad980757cf1
-- title:
--   The basis expansion of $\beta = (b + \sqrt{d})/2$
-- statement:
--   Let $f = \langle a, b, c\rangle$ be a form of discriminant
--   $d = \mathrm{quadDisc}\, m$ in the model $K = \mathbb{Q}(\sqrt{m})$, and let
--   $\beta = (b + \sqrt{d})/2$ be the classical generator of its ideal. Relative
--   to the integral basis $(1, \omega)$ of $\mathcal{O}_K$, the generator is
--   $\beta = \omega + (b-1)/2$ when $m \equiv 1 \pmod 4$ (where $b$ is odd) and
--   $\beta = \omega + b/2$ otherwise (where $b$ is even): in both cases $\beta$
--   is the second basis vector plus an explicit integer. This expansion is what
--   makes the ideal of a form a triangular change of basis away from
--   $\mathcal{O}_K$.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.beta_eq (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m)
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2 else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) :
    f.beta m = (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) +
      ((if m % 4 = 1 then (f.b - 1) / 2 else f.b / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by sorry

end ClassNumberFormula
