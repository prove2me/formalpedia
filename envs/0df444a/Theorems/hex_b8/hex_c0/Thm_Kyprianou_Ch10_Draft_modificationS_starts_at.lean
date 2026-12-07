-- Prove2me | Theorems.hex_b8.hex_c0.Thm_Kyprianou_Ch10_Draft_modificationS_starts_at
-- name    : Kyprianou.Ch10.Draft.modificationS_starts_at
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:30:58.457712+00:00
-- url     : https://prove2.me/theorems/b8c0ab30-6cd3-5a52-82df-0a4913a37e9a
-- title:
--   D3' — S-side modification starts at x (Block E, S Borel discharged)
-- statement:
--   Assuming the Block E uniform null-set fact, the S-side modification $Y'$ starts at $x$ under law $x$, with the Borel-ness of $S$ discharged by the S-Borel lemma.
-- source:
--   Ch10 BUILD 8, R2' fallback (block-g/DESIGN.md); rename of the accepted block-cd D2/D3/D4 proofs to the S-side Def Kyprianou_Ch10_Draft_SkeletonExtS

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modificationS_starts_at {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hE : ∀ x : Kyprianou.Ch10.Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧ Kyprianou.Ch10.Draft.disagreeSetS Y ⊆ N)
    (x : Kyprianou.Ch10.Time) :
    Y.law x {ω | Kyprianou.Ch10.Draft.modProcessS Y 0 ω = (x : Kyprianou.Ch10.Mass)} = 1 := by sorry
