-- Prove2me | Theorems.hex_61.hex_95.Thm_ssc_predicate_vertex
-- name    : ssc_predicate_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:47.657375+00:00
-- url     : https://prove2.me/theorems/61956ea4-8faf-59c5-8d1c-6c09734ec64b
-- title:
--   One-tape evaluator for a local predicate
-- statement:
--   A polynomial word predicate on descriptors and incident bits gives a uniform vertex TM on the contraction theorem's actual query encoding.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 2

import Definitions.hex_5b.hex_e4.Def_SscPredicateVertex
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.PredicateVertex Ssc.TapeTask Ssc.WordCode

theorem ssc_predicate_vertex (b : Predicate) (G : PredicateVertex.Gate b) :
    ∃q,∃M : Machine q,∃d,0<d ∧ ∀I : D1.Input,I.ell=1 → Evaluates M 1 d I (PredicateVertex.entry b I) := by sorry
