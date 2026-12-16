-- Prove2me | Theorems.hex_4b.hex_35.Thm_Sublemma_MO_mo_362173
-- name    : Sublemma.MO.mo_362173
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:37.695651+00:00
-- url     : https://prove2.me/theorems/4b35218c-0861-5e92-b5f2-ddc005d39104
-- title:
--   Commuting upper unitriangular matrices modulo an integer
-- statement:
--   For any natural number $p$, let
--
--   $$
--   U(a,b,c)=\begin{pmatrix}1&a&c\\0&1&b\\0&0&1\end{pmatrix}
--   $$
--
--   over $\mathbb Z/p\mathbb Z$. Then $U(a,b,c)$ and $U(x,y,z)$ commute exactly when $ay=xb$.
-- source:
--   https://mathoverflow.net/questions/362173

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_362173 : ∀ (p : ℕ) (a b c x y z : ZMod p),
    let U (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      !![1, a, c; 0, 1, b; 0, 0, 1]
    U a b c * U x y z = U x y z * U a b c ↔ a*y=x*b := by sorry
end Sublemma.MO
