-- Prove2me | Theorems.hex_54.hex_ad.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v10
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v10
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T16:43:23.15811+00:00
-- url     : https://prove2.me/theorems/54ad5a9f-dfc9-54b8-8215-342def1707ab
-- title:
--   The sixteenth obligation set of the chapter main theorem, tenth revision: the honest census
-- statement:
--   The sixteen obligations of the chapter main theorem, tenth revision: the honest census.
--
--   Three slots change against the ninth revision, which is the live parent card until this one is
--   published. Slots 7 and 8 (Corollary 10.8 and Corollary 10.9) now carry the repaired statement AND
--   the refutation of the FAITHFUL statement, so the goal records that the printed corollaries are
--   FALSE in this formalisation and not merely that a repaired version holds; the two pairs are
--   consistent, because the printed corollaries speak of the whole-path supremum and the finite-stop
--   total progeny, while the repaired ones speak of extinction and of the positive-time transform.
--   The refutations are the Proved cards Draft.result_10_8_refuted (fcf389c0) and
--   Draft.result_10_9_refuted (582792ea), which are the Proved Bridges counterexamples applied to the
--   faithful certificates. Slot 13 (Lemma 10.14) now carries the guarded twin of the round
--   thirty-one, Draft.result_10_14_v4 (0722d7b9), which keeps the source block verbatim and adds the
--   two named guards, the pinned filtrations and the almost-sure right-continuity under the tilted law,
--   instead of the round-twenty-four reading that REPLACES the filtrations by the natural past. Slots 9
--   and 10 now name the local certificate interfaces Round6.certTheorem10_10_v2 and
--   Round6.certLemma10_11_v2 instead of the card names; the two are the same term, and the change makes
--   the definition module compile on its own. The other eleven obligations are unchanged and are
--   discharged by the same published cards. No faithful parent card is retired and no guard is dropped
--   by this revision; the deviations are recorded in the round thirty-two mission comment, published
--   BEFORE this revision.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-two census of the sixteen obligations and the tenth revision of the chapter main theorem

import Definitions.hex_d9.hex_98.Def_Kyprianou_Ch10_Round32

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The sixteenth obligation set of the chapter main theorem, tenth revision:
the honest census.

Three slots change against the ninth revision, which is the live parent card
until this one is published.  Slots 7 and 8 (Corollary 10.8 and Corollary 10.9)
now carry the repaired statement AND the refutation of the FAITHFUL statement,
so the goal records that the printed corollaries are FALSE in this
formalisation and not merely that a repaired version holds; the two pairs are
consistent, because the printed corollaries speak of the whole-path
supremum and the finite-stop total progeny, while the repaired ones speak of
extinction and of the positive-time transform.  Slot 13 (Lemma 10.14) now
carries the guarded twin of the round thirty-one, which keeps the source
block verbatim and adds the two named guards - the pinned filtrations and the
almost-sure right-continuity under the tilted law - instead of the
round-twenty-four reading that REPLACES the filtrations by the natural past.
Slots 9 and 10 now name the local certificate interfaces
`Round6.certTheorem10_10_v2` and `Round6.certLemma10_11_v2` instead of the
card names; the two are the same term, and the change makes this module
compile on its own.  The other eleven obligations are unchanged from the
ninth revision and are discharged by the same published cards.

No faithful parent card is retired and no guard is dropped by this revision:
the deviations are recorded in the round thirty-two mission comment. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v10 :
    Kyprianou.Ch10.Round32.chapterTenMainResultsRepairedV10 := by
  sorry
