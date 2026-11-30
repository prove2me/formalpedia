-- Prove2me | Theorems.hex_78.hex_13.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_toSimplex_bijective
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:59.978392+00:00
-- url     : https://prove2.me/theorems/78139e82-380f-5e03-805f-f4156fe072ca
-- title:
--   Maximal Flag Code: to Simplex bijective
-- statement:
--   The explicit code map is bijective onto all maximal strict flags.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L584-L586
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L584-L586

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_bijective (hp : Nat.Prime p) :
    Function.Bijective (toSimplex hp : Code p → Simplex p (p - 1)) := by sorry
