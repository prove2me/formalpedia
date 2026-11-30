-- Prove2me | Theorems.hex_6d.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_Realization_chainSupported
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.chainSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:27.646169+00:00
-- url     : https://prove2.me/theorems/6dfd7813-0249-5fa4-89e3-30eb062eb264
-- title:
--   Realization: chain Supported
-- statement:
--   The nonzero coordinates form a chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L211-L213
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L211-L213

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.chainSupported (x : Realization p) :
    ChainSupported x := by sorry
