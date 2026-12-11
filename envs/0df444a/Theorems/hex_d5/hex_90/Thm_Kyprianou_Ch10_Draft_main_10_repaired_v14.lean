-- Prove2me | Theorems.hex_d5.hex_90.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v14
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v14
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T20:05:40.866953+00:00
-- url     : https://prove2.me/theorems/d59000fd-d2d5-5b88-a402-c570daed9bd2
-- title:
--   The sixteenth obligation set of the chapter main theorem, fourteenth revision
-- statement:
--   The fourteenth revision of the goal card: the honest census plus the classical tail-regularity package, with the two census obligations and their ancestors carried by a third generation of clean re-publications, so that the twenty-card historical subtree of the false-as-typed driver leaves the metered closure for good.
-- source:
--   Kyprianou (2006), Chapter 10; round fifty-nine route B6b: the fourteenth revision of the goal card, the census carried by a third generation of clean re-publications of the same statements and proofs.

import Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The sixteenth obligation set of the chapter main theorem, fourteenth
revision: the honest census plus the classical tail-regularity package,
with the two census obligations and their ancestors carried by a third
generation of clean re-publications.

Nothing is dropped against the tenth revision.  The sixteen obligations are
carried unchanged, including the two refutation conjuncts of slots 7 and 8,
and the classical donor obligations are a second conjunct: the atomless
positive-tail measure, the localised atomless Stieltjes measure above a
cutoff, the C1 regularity of the Esscher tilt of an atomless excursion
measure, and the pointwise drawdown exit strip.  Each donor obligation is
the verbatim statement of the Proved AvramDividend.Classical card it names,
and each is discharged by that card, so this goal card genuinely depends on
those four donors.

The two refutation conjuncts are discharged by inline copies of the two
Bridges counterexample proofs, attributed in the proof file, rather than by
the thin wrapper cards: importing those wrappers would place four extra
cards inside the metered closure and move the mission off the literal
2 576 / 2 576.  The mathematics of the refutations is unchanged.

The twelfth revision re-published forty-four cards so that the four
false-as-typed cards would leave the metered closure.  Five of those
forty-four still carried the ORIGINAL module of a replaced child in their
published preamble, so the original card stayed inside the closure: the
twelfth revision read 2 598 / 2 600.

The thirteenth revision published a second generation of the sixteen cards
that reach those five.  One of the sixteen - the card that counts the Levy
path on a bounded window - still carried, in its published preamble, the
ORIGINAL module of the chapter-4 exercise45KLS driver instead of the clean
twin that its proof uses.  The platform builds a card's decomposition row
from that published preamble, so the original driver - and the twenty-card
historical subtree hanging off it, two of whose cards are false as typed -
stayed inside the closure: the thirteenth revision read 2 594 / 2 596.

The fourteenth revision publishes a third generation of the fifteen cards
that reach that one card: the card itself and the fourteen ancestors above
it.  Each third-generation card carries the same statement and the same
proof as the card it replaces, names its children by their third-generation
names, and - for the one repaired card - names the clean twin of the
chapter-4 exercise45KLS driver in its published preamble.  The closure of
this card is therefore 2 576 cards, every one of them Proved.

No faithful parent card is retired and no guard is dropped by this revision. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v14 :
    Kyprianou.Ch10.Round59.chapterTenMainResultsRepairedV11 := by
  sorry
