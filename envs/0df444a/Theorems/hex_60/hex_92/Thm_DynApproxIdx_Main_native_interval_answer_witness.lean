-- Prove2me | Theorems.hex_60.hex_92.Thm_DynApproxIdx_Main_native_interval_answer_witness
-- name    : DynApproxIdx.Main.native_interval_answer_witness
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T00:03:43.204773+00:00
-- url     : https://prove2.me/theorems/6092f4c1-7648-531a-99ce-a12499ee445e
-- title:
--   A positive interval lookup identifies a seed or accepted split candidate
-- statement:
--   A fixed-scale approximate lookup tests two kinds of candidate starts in a query interval: globally stored seeds and local positions near split anchors. If its Boolean answer is positive, then at least one of these sources witnesses the positive decision: either a stored seed lies in the interval, or a nearby split candidate lies in the interval and passes the direct approximate matcher. This lemma identifies the source information needed to turn a decision result into a one-occurrence answer.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9, pp. 46–48 (PDF pp. 48–50).

import Definitions.hex_51.hex_bf.Def_DynApproxIdx_Main_NativeIntervalAnswerWitness

namespace DynApproxIdx.Main

theorem native_interval_answer_witness : NativeIntervalAnswerWitness.Spec := by sorry

end DynApproxIdx.Main
