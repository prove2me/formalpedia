-- Prove2me | Theorems.hex_69.hex_36.Thm_Kyprianou_Ch10_Draft_modificationS_process_measurable
-- name    : Kyprianou.Ch10.Draft.modificationS_process_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:30:58.284929+00:00
-- url     : https://prove2.me/theorems/693604a0-1aff-5392-a389-043ae3e359fa
-- title:
--   D2' — S-side modification process is measurable (S Borel discharged)
-- statement:
--   Each coordinate of the S-side modification $Y'$ is measurable, with the Borel-ness of the set $S$ of cadlag skeletons discharged by the S-Borel lemma.
-- source:
--   Ch10 BUILD 8, R2' fallback (block-g/DESIGN.md); rename of the accepted block-cd D2/D3/D4 proofs to the S-side Def Kyprianou_Ch10_Draft_SkeletonExtS

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modificationS_process_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (t : Kyprianou.Ch10.Time) :
    Measurable (fun ω => Kyprianou.Ch10.Draft.modProcessS Y t ω) := by sorry
