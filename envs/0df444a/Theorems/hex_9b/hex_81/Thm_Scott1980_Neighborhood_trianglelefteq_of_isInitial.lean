-- Prove2me | Theorems.hex_9b.hex_81.Thm_Scott1980_Neighborhood_trianglelefteq_of_isInitial
-- name    : Scott1980.Neighborhood.trianglelefteq_of_isInitial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:34.298028+00:00
-- url     : https://prove2.me/theorems/9b819bdc-39d1-594a-a685-956e2bac5a3e
-- title:
--   Neighborhood: trianglelefteq of is Initial
-- statement:
--   **Theorem 6.16 (Scott 1981, PRG-19).** If `T` is continuous on maps and `D` is an initial
--   `T`-algebra, then for any system `E ≅ T(E)` we have `D ⊴ E`: the initial algebra embeds as a
--   subdomain of every solution of the domain equation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L92-L296
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L92-L296

import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_8e.hex_87.Def_Scott1980_Neighborhood_Proposition67
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Definitions.hex_29.hex_16.Def_Scott1980_Neighborhood_Theorem616
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w

theorem Scott1980.Neighborhood.trianglelefteq_of_isInitial
    (T : Endofunctor DomainObj.{w}) (hT : ContinuousOnMaps T)
    (Dalg : TAlgebra T) (hinit : IsInitial Dalg)
    (E : DomainObj.{w}) (isoE : Iso (T.obj E) E) :
    Dalg.carrier.sys ⊴ E.sys := by sorry
