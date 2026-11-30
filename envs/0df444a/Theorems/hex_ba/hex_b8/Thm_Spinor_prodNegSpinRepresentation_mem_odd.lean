-- Prove2me | Theorems.hex_ba.hex_b8.Thm_Spinor_prodNegSpinRepresentation_mem_odd
-- name    : Spinor.prodNegSpinRepresentation_mem_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:29.995168+00:00
-- url     : https://prove2.me/theorems/bab89242-26e3-513e-a8bf-255bcbec29e5
-- title:
--   Spinor: prod Neg Spin Representation mem odd
-- statement:
--   The doubled chosen spin representation preserves the odd diagonal half-spin space.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L282-L289
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L282-L289

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]

theorem Spinor.prodNegSpinRepresentation_mem_odd (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {g : spinGroup (Q.prod <| -Q)} {x : prodNegSpinorModule (K := K) (V := V)}
    (hx : x ∈ oddProdNegSpinorModule (K := K) (V := V)) :
    prodNegSpinRepresentation (K := K) (V := V) Q hQ g x ∈
      oddProdNegSpinorModule (K := K) (V := V) := by sorry
