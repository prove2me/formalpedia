-- Prove2me | Theorems.hex_74.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_relabel_restrict
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.relabel_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:54.653429+00:00
-- url     : https://prove2.me/theorems/74814098-e11a-57db-84aa-ed7476b92a71
-- title:
--   Simplex: relabel restrict
-- statement:
--   Relabelling commutes with taking abstract faces.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L334-L340
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L334-L340

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.relabel_restrict
    (sigma : Equiv.Perm (Fin p))
    (s : Simplex p d) (f : FaceMap m d) :
    (s.restrict f).relabel sigma = (s.relabel sigma).restrict f := by sorry
