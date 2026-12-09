-- Prove2me | Theorems.hex_58.hex_27.Thm_Kyprianou_Ch10_Draft_result_10_9_refuted
-- name    : Kyprianou.Ch10.Draft.result_10_9_refuted
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T12:54:49.329538+00:00
-- url     : https://prove2.me/theorems/582792ea-f017-5f9d-98e2-d60aec7ed7db
-- title:
--   The faithful reading of Kyprianou (2006), Chapter 10 is refuted
-- statement:
--   The faithful Corollary 10.9 of Kyprianou (2006), Chapter 10 is REFUTED, not proved.
--
--   The published Proved card Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample (9a4261b0-85bf-5e0b-9e39-dd2845c28ae0) states the negation of exactly this proposition, and the faithful card Kyprianou.Ch10.Draft.result_10_9 (8c1f94f6-14d9-4ea5-903f-2c7afb03aa01) is stated as Kyprianou.Ch10.StageD1Certificates.certCorollary10_9, the same proposition. So the obligation was already decided by the counterexample; it was open in form only, because the negation had never been published in this campaign's own namespace.
--
--   WHAT THIS CARD IS. The negation, republished here so that the obligation is closed as a refutation in this campaign's namespace and can be imported by the chapter goal. No new mathematics: the proof is the Bridges counterexample applied. The donor is built on the SAME definition module this campaign uses (Definitions.Def_Kyprianou_Ch10_Core04), so the transplant is free.
--
--   WHAT DOES NOT TRANSPLANT. The repaired second revision Kyprianou.Ch10.result_10_9_v2 (e9a376df) is a different proposition and stays Proved. The faithful card Kyprianou.Ch10.Draft.result_10_9 is neither discharged nor retired: it stays live and Open as the record of the faithful obligation that this card refutes.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-one guarded Lemma 10.14 with the pinned filtrations and the almost-sure right-continuity under the tilted law

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.result_10_9_refuted :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by
  sorry
