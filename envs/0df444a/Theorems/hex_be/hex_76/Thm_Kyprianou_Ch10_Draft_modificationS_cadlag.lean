-- Prove2me | Theorems.hex_be.hex_76.Thm_Kyprianou_Ch10_Draft_modificationS_cadlag
-- name    : Kyprianou.Ch10.Draft.modificationS_cadlag
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:31:49.050257+00:00
-- url     : https://prove2.me/theorems/be76dcd0-2455-5bc6-8f94-8d34f13eb431
-- title:
--   D4' — S-side modification is right-continuous everywhere
-- statement:
--   The S-side modification $Y'$ is right-continuous at every time for every $\\omega$: on $S$ it is the cadlag extension, off $S$ it is constantly $0$.
-- source:
--   Ch10 BUILD 8, R2' fallback (block-g/DESIGN.md); rename of the accepted block-cd D2/D3/D4 proofs to the S-side Def Kyprianou_Ch10_Draft_SkeletonExtS

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modificationS_cadlag {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    ∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
      Tendsto (fun s : Kyprianou.Ch10.Time => Kyprianou.Ch10.Draft.modProcessS Y s ω) (nhdsWithin t (Set.Ici t))
        (𝓝 (Kyprianou.Ch10.Draft.modProcessS Y t ω)) := by sorry
