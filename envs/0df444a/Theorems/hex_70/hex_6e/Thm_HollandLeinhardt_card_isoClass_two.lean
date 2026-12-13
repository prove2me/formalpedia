-- Prove2me | Theorems.hex_70.hex_6e.Thm_HollandLeinhardt_card_isoClass_two
-- name    : HollandLeinhardt.card_isoClass_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:30:32.631707+00:00
-- url     : https://prove2.me/theorems/706e16a4-1a57-581c-bb88-955c387ed253
-- title:
--   There are 3 dyad types
-- statement:
--   The number of isomorphism classes of digraphs on 2 nodes (`IsoClass 2`) is
--   $$3,$$
--   namely mutual, asymmetric and null dyads.
--
--   _Role:_ the dyad census of Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3, §14.3.2.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L48-L49

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt

theorem HollandLeinhardt.card_isoClass_two : Fintype.card (IsoClass 2) = 3 := by sorry
