-- Prove2me | Theorems.hex_67.hex_56.Thm_HollandLeinhardt_card_isoClass_three
-- name    : HollandLeinhardt.card_isoClass_three
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:30:56.014664+00:00
-- url     : https://prove2.me/theorems/675619da-5608-57bb-a55f-fa93f7db3569
-- title:
--   There are 16 triad types
-- statement:
--   The number of isomorphism classes of digraphs on 3 nodes (`IsoClass 3`) is
--   $$16,$$
--   the triad types 003, 012, 102, …, 300 of the MAN classification.
--
--   _Role:_ the triad census of Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3, §14.3.2.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L51-L53

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt

theorem HollandLeinhardt.card_isoClass_three : Fintype.card (IsoClass 3) = 16 := by sorry
