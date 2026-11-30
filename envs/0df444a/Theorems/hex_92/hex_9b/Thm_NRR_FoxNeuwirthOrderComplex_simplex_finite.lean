-- Prove2me | Theorems.hex_92.hex_9b.Thm_NRR_FoxNeuwirthOrderComplex_simplex_finite
-- name    : NRR.FoxNeuwirthOrderComplex.simplex_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:11.21471+00:00
-- url     : https://prove2.me/theorems/929bf5ad-307c-5394-9e93-3fca517f7dbe
-- title:
--   Fox Neuwirth Order Complex: simplex finite
-- statement:
--   The order complex has a finite simplex type in every
--   fixed dimension.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L354-L356
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L354-L356

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.simplex_finite (p d : Nat) :
    Finite (Simplex p d) := by sorry
