-- Prove2me | Theorems.hex_ad.hex_e3.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v4
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v4
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T03:46:51.166226+00:00
-- url     : https://prove2.me/theorems/ade3db59-3043-5d3d-aeef-822f195c41ce
-- title:
--   Repaired Chapter 10 main theorem, fourth revision
-- statement:
--   The sixteen obligations of the chapter main theorem with the Exercise 10.2 obligation taken from the published repair, so that the goal can auto-resolve when every one of them is proved.
-- source:
--   Kyprianou (2006), Chapter 10; round fifteen: fourth revision of the repaired chapter main theorem, replacing the refuted Exercise 10.2 card with the published repair

import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The repaired Chapter 10 main theorem, fourth revision: the sixteen
    obligations of the chapter, with the Exercise 10.2 obligation taken from the
    published repair, so that the goal can auto-resolve when every one of them
    is proved. The third revision imported the refuted card
    `Kyprianou.Ch10.Draft.exercise_10_2`, whose statement is exactly the third
    revision's Exercise 10.2 conjunct, so that goal could never resolve. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v4 :
    Kyprianou.Ch10.Round15.chapterTenMainResultsRepairedV4 := by
  sorry
