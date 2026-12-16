-- Prove2me | Theorems.hex_d0.hex_22.Thm_Sublemma_MO_mo_250892
-- name    : Sublemma.MO.mo_250892
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:38.11127+00:00
-- url     : https://prove2.me/theorems/d022d476-7b68-57b0-97e6-6a4cf70b065b
-- title:
--   A trace-zero orthogonal symmetry of a diagonal matrix
-- statement:
--   Let $A=\operatorname{diag}(4,3,2,1)$ and $Q=\operatorname{diag}(1,1,-1,-1)$ over the reals. Verify that $QQ^\top=I$, $QAQ^\top=A$, $\operatorname{tr}Q=0$, $A+A=\operatorname{diag}(8,6,4,2)$ and $4+4+1+1<8+6$.
-- source:
--   https://mathoverflow.net/questions/250892

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_250892 :
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![4,0,0,0; 0,3,0,0; 0,0,2,0; 0,0,0,1]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
  let D : Matrix (Fin 4) (Fin 4) ℝ := !![8,0,0,0; 0,6,0,0; 0,0,4,0; 0,0,0,2]
  Q * Q.transpose = 1 ∧ Q * A * Q.transpose = A ∧
    Q.trace = 0 ∧ A + A = D ∧ (4 + 4 + 1 + 1 : ℝ) < 8 + 6 := by sorry
end Sublemma.MO
