-- Prove2me | Theorems.hex_95.hex_7c.Thm_GreedyUniformity_fibre_mixedSpiderNoncenter_eq_sdiff
-- name    : GreedyUniformity.fibre_mixedSpiderNoncenter_eq_sdiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:56.753803+00:00
-- url     : https://prove2.me/theorems/957c363b-ffc4-5a49-90c4-d3c5b74fc89c
-- title:
--   Greedy Uniformity: fibre mixed Spider Noncenter eq sdiff
-- statement:
--   The exact non-centre fibre is one orientation class with its exceptional
--   centre-first orders removed.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L192-L231
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L192-L231

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.fibre_mixedSpiderNoncenter_eq_sdiff
    (hl : 0 < l) (S : Finset (Fin k)) :
    fibre (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) =
      mixedSpiderOrientationOrders (l := l) S \
        mixedSpiderExceptionalOrders (l := l) S := by sorry
