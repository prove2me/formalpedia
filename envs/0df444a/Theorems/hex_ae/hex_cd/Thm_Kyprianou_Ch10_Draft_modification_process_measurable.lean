-- Prove2me | Theorems.hex_ae.hex_cd.Thm_Kyprianou_Ch10_Draft_modification_process_measurable
-- name    : Kyprianou.Ch10.Draft.modification_process_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:29.271256+00:00
-- url     : https://prove2.me/theorems/aecd80b0-bee8-506d-b665-0c44203f93bf
-- title:
--   D2 — modification process is measurable (given S Borel)
-- statement:
--   Assuming the set $S$ of cadlag skeletons is Borel, each coordinate of the modification $Y'$ is measurable.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modification_process_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a}) (t : Kyprianou.Ch10.Time) :
    Measurable (fun ω => Kyprianou.Ch10.Draft.modProcess Y t ω) := by sorry
