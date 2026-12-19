-- Prove2me | Theorems.hex_be.hex_b3.Thm_ReversiblePinsDegreeOneCriterion
-- name    : ReversiblePinsDegreeOneCriterion
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T00:30:44.700496+00:00
-- url     : https://prove2.me/theorems/beb3e81f-ca69-5f5b-b468-b67e4a31924b
-- title:
--   Degree-one IPS iff an oppositely pinned reversible component exists
-- statement:
--   For finite directed implication systems over F₂ with native implication, positive-pin, negative-pin, and Boolean-defect slots, a source-linear ordinary IPS certificate exists exactly when some reversible-edge connected component contains pins of both signs. The result includes empty systems, repeated constraints after coefficient aggregation, self-loops, and opposite pins at one vertex.
-- source:
--   /tmp/p13-remote-scan-sh4h0tzk/fresh18/campaign-04-06.txt:486-510

import Definitions.hex_ce.hex_ae.Def_ReversiblePinsDegreeOneIff
open ReversiblePins

theorem ReversiblePinsDegreeOneCriterion {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (Pos Neg : Finset V) : DegreeOneIPS E Pos Neg ↔ OppositePinsReversiblyConnected E Pos Neg := by sorry
