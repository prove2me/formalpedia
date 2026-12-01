-- Prove2me | Theorems.hex_4a.hex_ba.Thm_GreedyUniformity_priorityCertificate_mixedSpiderCenter_iff
-- name    : GreedyUniformity.priorityCertificate_mixedSpiderCenter_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:55.722183+00:00
-- url     : https://prove2.me/theorems/4abaa817-3834-5462-8932-0a09387296da
-- title:
--   Greedy Uniformity: priority Certificate mixed Spider Center iff
-- statement:
--   The Greedy Uniformity construction uses the priority Certificate mixed Spider Center iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L91-L125
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean#L91-L125

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.priorityCertificate_mixedSpiderCenter_iff
    (order : List (MixedSpiderVertex k l)) :
    PriorityCertificate (mixedSpider k l)
        (mixedSpiderCenterSet k l) order ↔
      MixedSpiderCenterOrderCertificate order := by sorry
