-- Prove2me | Theorems.hex_6e.hex_f3.Thm_MindUploadingTheory_randomization_cannot_improve_finite_test
-- name    : MindUploadingTheory.randomization_cannot_improve_finite_test
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:20:05.233055+00:00
-- url     : https://prove2.me/theorems/6ef3f18e-18bc-535e-b5ce-fbcbd29f9d19
-- title:
--   Randomized finite-history tests admit a deterministic competitor
-- statement:
--   For a valid finite rational model and any rational-valued randomized observation-history policy, a deterministic observation-history policy achieves at least the same finite-horizon alarm probability.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05 policy convention: a scalar expected alarm objective, finite action choices and finite horizon; no multiple-objective or worst-case-controller purification claim.

import Definitions.hex_05.hex_5d.Def_MUT_FiniteTestProblems
import Definitions.hex_ad.hex_c8.Def_MUT_SuccinctTestProblems
open scoped BigOperators

namespace MindUploadingTheory

theorem randomization_cannot_improve_finite_test
    (d : FiniteTestData) (hd : ValidFiniteTest d)
    (pi : RandomizedFiniteTestPolicy d)
    (hpi : ValidRandomizedFiniteTestPolicy d pi) :
    ∃ sigma : FiniteTestPolicy d,
      randomizedFiniteTestInitialValue d pi ≤ finiteTestInitialValue d sigma := by sorry

end MindUploadingTheory
