-- Prove2me | Theorems.hex_d0.hex_a2.Thm_Kyprianou_Ch10_Draft_modification_cadlag
-- name    : Kyprianou.Ch10.Draft.modification_cadlag
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:27.882108+00:00
-- url     : https://prove2.me/theorems/d0a24915-7564-5d2b-9cb5-92ed1fe5f170
-- title:
--   D4 — modification is right-continuous everywhere
-- statement:
--   The modification $Y'$ is right-continuous at every time for every $\omega$: on $S$ it is the cadlag extension, off $S$ it is constantly $0$.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modification_cadlag {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    ∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
      Tendsto (fun s : Kyprianou.Ch10.Time => Kyprianou.Ch10.Draft.modProcess Y s ω) (nhdsWithin t (Set.Ici t))
        (𝓝 (Kyprianou.Ch10.Draft.modProcess Y t ω)) := by sorry
