-- Prove2me | Theorems.hex_8c.hex_91.Thm_NRR_StandardSimplex_exists_pos
-- name    : NRR.StandardSimplex.exists_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:53.72255+00:00
-- url     : https://prove2.me/theorems/8c91d7b0-df48-5663-9da8-ff9d2279178e
-- title:
--   Standard Simplex: exists pos
-- statement:
--   Every barycentric point has at least one strictly positive coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L36-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean#L36-L44

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.StandardSimplex

theorem NRR.StandardSimplex.exists_pos {d : Nat} (w : StandardSimplex d) :
    ∃ i : Fin (d + 1), 0 < w i := by sorry
