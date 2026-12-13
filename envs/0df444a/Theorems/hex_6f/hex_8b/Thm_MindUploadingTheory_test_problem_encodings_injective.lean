-- Prove2me | Theorems.hex_6f.hex_8b.Thm_MindUploadingTheory_test_problem_encodings_injective
-- name    : MindUploadingTheory.test_problem_encodings_injective
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:19:38.83826+00:00
-- url     : https://prove2.me/theorems/6f8bec73-c75b-53aa-9adb-1eefe10c0e64
-- title:
--   The three test encodings identify their full inputs
-- statement:
--   The encodings of explicit finite tests, fixed-controller tests and succinct deterministic tests are injective, so distinct complete inputs cannot silently share a decision instance.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05 encoding obligation; canonical binary rational encodings and explicit list boundaries.

import Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
import Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
open scoped BigOperators

namespace MindUploadingTheory

theorem test_problem_encodings_injective :
    Function.Injective finiteTestCode ∧
    Function.Injective controllerTestCode ∧
    Function.Injective succinctTestCode := by sorry

end MindUploadingTheory
