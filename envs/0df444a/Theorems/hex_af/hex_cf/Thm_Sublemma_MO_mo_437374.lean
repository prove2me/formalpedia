-- Prove2me | Theorems.hex_af.hex_cf.Thm_Sublemma_MO_mo_437374
-- name    : Sublemma.MO.mo_437374
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:43:59.469762+00:00
-- url     : https://prove2.me/theorems/afcf08c2-74e5-515a-b9d0-ebc92b81535a
-- title:
--   Seven harmonic cubics in three variables
-- statement:
--   Every real linear combination of $xyz$, $-x^3+3xy^2$, $3x^2y-y^3$, $3y^2z-z^3$, $-y^3+3yz^2$, $3x^2z-z^3$ and $-x^3+3xz^2$ has zero Laplacian.
-- source:
--   https://mathoverflow.net/questions/437374

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_437374 : ∀ a : Fin 7 → ℝ,
    let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let p : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (a 0) * (x * y * z) + MvPolynomial.C (a 1) * (-x ^ 3 + 3 * x * y ^ 2) +
      MvPolynomial.C (a 2) * (3 * x ^ 2 * y - y ^ 3) + MvPolynomial.C (a 3) * (3 * y ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 4) * (-y ^ 3 + 3 * y * z ^ 2) + MvPolynomial.C (a 5) * (3 * x ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 6) * (-x ^ 3 + 3 * x * z ^ 2)
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := by sorry
end Sublemma.MO
