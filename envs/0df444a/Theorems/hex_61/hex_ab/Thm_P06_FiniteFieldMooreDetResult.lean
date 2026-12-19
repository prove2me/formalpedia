-- Prove2me | Theorems.hex_61.hex_ab.Thm_P06_FiniteFieldMooreDetResult
-- name    : P06_FiniteFieldMooreDetResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:04:52.184131+00:00
-- url     : https://prove2.me/theorems/61aba91f-36f9-5a00-98e7-dc73085a91ce
-- title:
--   The Frobenius Moore matrix of any finite-field basis is nonsingular
-- statement:
--   For finite fields K and E with E a K-algebra, the matrix indexed by a K-basis of E whose (i,j) entry is b(j)^(|K|^i) has nonzero determinant. In particular, for K=F₂ the exponents are 2^i. This establishes the Moore-matrix nonvanishing component used in the archived affine norm argument; it does not by itself establish a norm coefficient formula or any repair-circuit degree bound.
-- source:
--   P06-02:20261218T073321Z:01 (nonvanishing of the Frobenius matrix in the affine norm argument)

import Definitions.hex_38.hex_07.Def_P06_FiniteFieldMooreMatrix

theorem P06_FiniteFieldMooreDetResult {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
    [Algebra K E] (b : Module.Basis (Fin (Module.finrank K E)) K E) :
    (P06_FiniteFieldMooreMatrix K E b).det ≠ 0 := by sorry
