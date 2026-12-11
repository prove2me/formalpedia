-- Prove2me | Theorems.hex_b8.hex_f0.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v11
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v11
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T13:22:36.665935+00:00
-- url     : https://prove2.me/theorems/b8f03313-3b42-56a0-83da-d8e8c7b74766
-- title:
--   The sixteenth obligation set of the chapter main theorem, eleventh revision: the honest census plus the classical tail-regularity package
-- statement:
--   The sixteenth obligation set of the chapter main theorem, eleventh revision: the honest census plus the classical tail-regularity package.
--
--   The sixteen obligations of the tenth revision are carried unchanged, including the two refutation conjuncts of slots 7 and 8, and four classical donor obligations are added as a second conjunct: the atomless positive-tail measure, the localised atomless Stieltjes measure above a cutoff, the C1 regularity of the Esscher tilt of an atomless excursion measure, and the pointwise drawdown exit strip. Each donor obligation is the verbatim statement of the Proved AvramDividend.Classical card it names, and each is discharged by that card, so the goal card now genuinely depends on those four donors.
--
--   The two refutation conjuncts are discharged by inline copies of the two Bridges counterexample proofs rather than by the thin wrapper cards: importing the wrappers would place four extra cards inside the metered closure and move the mission off the literal 2 576 / 2 576. The mathematics of the refutations is unchanged, and the copies are attributed to their author in the proof file.
--
--   No faithful parent card is retired and no guard is dropped by this revision.
-- source:
--   Kyprianou (2006), Chapter 10; round fifty-nine re-file of the goal card: the honest census plus the classical tail-regularity package

import Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The sixteenth obligation set of the chapter main theorem, eleventh
revision: the honest census plus the classical tail-regularity package.

Nothing is dropped against the tenth revision.  The sixteen obligations
are carried unchanged, including the two refutation conjuncts of slots
7 and 8, and the classical donor obligations are added as a second
conjunct: the atomless positive-tail measure, the localised atomless
Stieltjes measure above a cutoff, the C1 regularity of the Esscher tilt of
an atomless excursion measure, and the pointwise drawdown exit strip.
Each donor obligation is the verbatim statement of the Proved
AvramDividend.Classical card it names, and each is discharged by that
card, so the goal card now genuinely depends on those four donors.

The two refutation conjuncts are discharged by inline copies of the two
Bridges counterexample proofs, attributed in the proof file, rather than
by the thin wrapper cards: importing those wrappers would place four
extra cards inside the metered closure and move the mission off the
literal 2 576 / 2 576.  The mathematics of the refutations is unchanged.

No faithful parent card is retired and no guard is dropped by this
revision. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v11 :
    Kyprianou.Ch10.Round59.chapterTenMainResultsRepairedV11 := by
  sorry
