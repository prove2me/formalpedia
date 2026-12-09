-- Prove2me | Theorems.hex_b7.hex_a5.Thm_BoundInfo_eq_E_1
-- name    : BoundInfo.eq_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:37.110897+00:00
-- url     : https://prove2.me/theorems/b7a5071b-b088-56d0-b168-f3be0af0ba90
-- title:
--   Eq. (E.1): the Table I slices in the basis $A,B$
-- statement:
--   $M_0=\frac23A-\frac16B$, $M_1=-\frac16A+\frac23B$, $M_\perp=\frac12A+\frac12B$, as identities of real $2\times2$ matrices.
--
--   Differences from the source:
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (E.1) (slices in the basis A, B), p. 11

import Mathlib
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (E.1), arXiv:2607.25838v2, p. 11: in the basis `A, B` of Appendix D the slices of the
Table I source read `M₀ = (2/3)A − (1/6)B`, `M₁ = −(1/6)A + (2/3)B`, `M_⊥ = (1/2)A + (1/2)B`. -/
theorem eq_E_1 :
    tableISlice (some 0) = (2 / 3 : ℝ) • matA - (1 / 6 : ℝ) • matB ∧
    tableISlice (some 1) = -(1 / 6 : ℝ) • matA + (2 / 3 : ℝ) • matB ∧
    tableISlice none = (1 / 2 : ℝ) • matA + (1 / 2 : ℝ) • matB := by sorry

end BoundInfo
