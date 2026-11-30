-- Prove2me | Theorems.hex_8d.hex_ee.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_maximal_zero_isVertex
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.maximal_zero_isVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:03.074198+00:00
-- url     : https://prove2.me/theorems/8deeba99-c9f8-5016-85bf-a98b2e297e8f
-- title:
--   Simplex: maximal zero is Vertex
-- statement:
--   The initial vertex of a maximal strict flag is all-singleton.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L286-L296
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L286-L296

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.maximal_zero_isVertex
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (s (MaximalFlagCode.simplexIndex hp (MaximalFlagCode.firstStage hp))).IsVertex := by sorry
