-- Prove2me | Theorems.hex_7f.hex_7b.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_integralCoefficient_eq_of_init_eq_of_final_top
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.integralCoefficient_eq_of_init_eq_of_final_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:42:48.798729+00:00
-- url     : https://prove2.me/theorems/7f7bbd42-6e27-5d08-8cf6-befa47d9dbd9
-- title:
--   Top Flag Subdivision: integral Coefficient eq of init eq of final top
-- statement:
--   Special case used for terminal faces: once all preceding vertices agree and both final
--   vertices are top cells, the flag coefficients agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L150-L167
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean#L150-L167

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.integralCoefficient_eq_of_init_eq_of_final_top
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (hinit : ∀ i : Fin (p - 1), s i.castSucc = t i.castSucc)
    (hs : (s (Fin.last (p - 1))).IsTop)
    (ht : (t (Fin.last (p - 1))).IsTop) :
    integralCoefficient s = integralCoefficient t := by sorry
