-- Prove2me | Theorems.hex_85.hex_60.Thm_MindUploadingTheory_finite_test_observation_complexity
-- name    : MindUploadingTheory.finite_test_observation_complexity
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:20:13.182245+00:00
-- url     : https://prove2.me/theorems/8560202a-e817-5b96-a9fe-53371c6bcf66
-- title:
--   Full and partial observation have different uniform complexity bounds
-- statement:
--   With explicit finite rational transition tables and unary horizon, optimizing the probability of a detected discrepancy is in polynomial time under full observation and PSPACE-complete under partial observation. Both claims refer to the exact finite-alphabet machine and bit-string encodings in the shared definition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05 main question and A05-L2, selected explicit-table/unary-horizon class. Papadimitriou and Tsitsiklis 1987 supplies the established background; the reachability/monitor reduction and bit-level classes are formal obligations.

import Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
import Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
open scoped BigOperators

namespace MindUploadingTheory

theorem finite_test_observation_complexity :
    TestPolynomialTime FullObservationTest ∧
    TestPSpaceComplete PartialObservationTest := by sorry

end MindUploadingTheory
