-- Prove2me | Theorems.hex_d9.hex_47.Thm_ClassNumberFormula_BinaryQuadForm_eval_comp
-- name    : ClassNumberFormula.BinaryQuadForm.eval_comp
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:10.48637+00:00
-- url     : https://prove2.me/theorems/d947ea9c-0107-56a0-92e7-dc5f35223885
-- title:
--   Evaluating a substituted form is substituting the arguments
-- statement:
--   The value of a substituted form at $(x, y)$ is the value of the original
--   form at the substituted point: if $\gamma = \begin{pmatrix} p & q \\ r & s
--   \end{pmatrix}$ then $(f \circ \gamma)(x, y) = f(px + qy,\ rx + sy)$. This is
--   the pointwise content of the substitution operation on forms.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.eval_comp (f : BinaryQuadForm)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x y : ℤ) :
    (f.comp γ).eval x y =
      f.eval ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * x + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * y)
             ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * x + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * y) := by sorry

end ClassNumberFormula
