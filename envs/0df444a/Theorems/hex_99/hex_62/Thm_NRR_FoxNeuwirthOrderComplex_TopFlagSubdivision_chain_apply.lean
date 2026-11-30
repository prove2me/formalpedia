-- Prove2me | Theorems.hex_99.hex_62.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_chain_apply
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:18.243867+00:00
-- url     : https://prove2.me/theorems/9962fdc3-40d4-57ae-bc59-636661093946
-- title:
--   Top Flag Subdivision: chain apply
-- statement:
--   The Top Flag Subdivision construction uses the chain apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L73-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L73-L75

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_apply (s : Simplex p (p - 1)) :
    chain s = (integralCoefficient s : ZMod p) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_apply
