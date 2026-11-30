-- Prove2me | Theorems.hex_a1.hex_7a.Thm_Nikodym_LowerBound_exists_repr_of_mem_restrictionSpace
-- name    : Nikodym.LowerBound.exists_repr_of_mem_restrictionSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:37.410697+00:00
-- url     : https://prove2.me/theorems/a17ac3d0-0152-5fad-8991-348bd98f3395
-- title:
--   Lower Bound: exists repr of mem restriction Space
-- statement:
--   Blueprint F02: every element of `V_I(t)` has a representative in `P_{d,≤t}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L73-L76
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L73-L76

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.exists_repr_of_mem_restrictionSpace {v : MvPolynomial (Fin d) K ⧸ I}
    (hv : v ∈ restrictionSpace I t) :
    ∃ f ∈ restrictTotalDegree (Fin d) K t, Ideal.Quotient.mk I f = v := by sorry
