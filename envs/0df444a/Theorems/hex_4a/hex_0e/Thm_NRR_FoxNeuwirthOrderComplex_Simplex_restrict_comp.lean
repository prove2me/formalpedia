-- Prove2me | Theorems.hex_4a.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_comp
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:40.536765+00:00
-- url     : https://prove2.me/theorems/4a0e5acf-a280-5901-8460-63a287f4685c
-- title:
--   Simplex: restrict comp
-- statement:
--   The Simplex construction uses the restrict comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L326-L331
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L326-L331

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.restrict_comp
    (s : Simplex p d) (f : FaceMap m d) (g : FaceMap l m) :
    (s.restrict f).restrict g = s.restrict (f.comp g) := by sorry
