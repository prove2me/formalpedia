-- Prove2me | Theorems.hex_5b.hex_60.Thm_ElliottHalberstam_LSeries_fourCoeff
-- name    : ElliottHalberstam.LSeries_fourCoeff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:01:52.116616+00:00
-- url     : https://prove2.me/theorems/5b60b54a-6d35-54d2-a9f1-c5f0e1763c9a
-- title:
--   The Dirichlet series of the four-fold product
-- statement:
--   For Dirichlet characters $\chi_1, \chi_2, \chi_3$ and $\operatorname{Re} s > 1$,
--   $$\sum_{n \ge 1}\frac{a(n)}{n^s} = \zeta(s)\,L(s,\chi_1)\,L(s,\chi_2)\,L(s,\chi_3),$$
--   where $a = (1 * \chi_1) * (\chi_2 * \chi_3)$ (`fourCoeff`).
--
--   _Role:_ identifies the Dirichlet series whose coefficients are shown to be non-negative.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelCoefficients.lean#L118-L128

import Mathlib
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.LSeries_fourCoeff [NeZero q1] [NeZero q2] [NeZero q3] (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(fourCoeff χ1 χ2 χ3) s
      = riemannZeta s * (LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s)) := by sorry
