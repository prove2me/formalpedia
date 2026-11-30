-- Prove2me | Theorems.hex_8b.hex_f1.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_support_restrict_subset
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.support_restrict_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:08.433011+00:00
-- url     : https://prove2.me/theorems/8bf18a9b-855d-5269-8026-0570eb30d23d
-- title:
--   Simplex: support restrict subset
-- statement:
--   The support of an abstract face is contained in the support of the ambient simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L343-L348
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L343-L348

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.support_restrict_subset
    (s : Simplex p d) (f : FaceMap m d) :
    (s.restrict f).support ⊆ s.support := by sorry
