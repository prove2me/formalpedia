-- Prove2me | Theorems.hex_5c.hex_56.Thm_CatalanHashing_Dynamic_ps_line_reversal
-- name    : CatalanHashing.Dynamic.ps_line_reversal
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T17:40:04.512168+00:00
-- url     : https://prove2.me/theorems/5c562485-7d04-513f-bb90-a0931b750d30
-- title:
--   Volume preservation for finite processor sharing on the real line
-- statement:
--   Fix positive sizes for a finite set of labeled jobs. Start the processor-sharing queue empty on the real line and let $D(a)$ be its vector of departure times from the arrival vector $a$. Then $a\mapsto-D(a)$ preserves Lebesgue measure on the space of arrival vectors. This is the unwrapped time-reversal result used in passing to a circular queue at an idle cut.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, Appendix B, Observation B.2 and the event-order argument of Lemma B.3, adapted to finite processor sharing on the line. https://arxiv.org/html/2611.05235v1#A2

import Definitions.hex_03.hex_f6.Def_CatalanHashing_Dynamic_ProcessorSharingLine

open MeasureTheory

namespace CatalanHashing.Dynamic

theorem ps_line_reversal {ι : Type*} [Fintype ι] [DecidableEq ι] (size : ι → ℝ)
    (hsize : ∀ i, 0 < size i) :
    MeasurePreserving (ProcessorSharingLine.lineReverse size) volume volume := by sorry

end CatalanHashing.Dynamic
