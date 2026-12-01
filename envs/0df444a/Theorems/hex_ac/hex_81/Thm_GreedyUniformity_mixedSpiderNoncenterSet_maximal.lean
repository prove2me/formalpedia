-- Prove2me | Theorems.hex_ac.hex_81.Thm_GreedyUniformity_mixedSpiderNoncenterSet_maximal
-- name    : GreedyUniformity.mixedSpiderNoncenterSet_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:30.962297+00:00
-- url     : https://prove2.me/theorems/ac81c249-dc77-5de2-a53d-9f146fd08b5d
-- title:
--   Greedy Uniformity: mixed Spider Noncenter Set maximal
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Noncenter Set maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L111-L129
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L111-L129

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderNoncenterSet_maximal
    (hl : 0 < l) (S : Finset (Fin k)) :
    IsMaximalIndependent (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) := by sorry
