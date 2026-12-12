-- Prove2me | Theorems.hex_7c.hex_c9.Thm_MindUploadingTheory_boundary_bayes_risk_and_attainment
-- name    : MindUploadingTheory.boundary_bayes_risk_and_attainment
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:23.37083+00:00
-- url     : https://prove2.me/theorems/7cc9d51f-2670-50f2-a0a2-0fd0c336ddfd
-- title:
--   Exact cell risks and attaining task decoders
-- statement:
--   For every candidate and task with a valid finite law and nonnegative loss, the minimum over all decoders equals the sum of the minimum unnormalized risk in each observation cell. One decoder attains all cell minima simultaneously. Empty-probability cells require no conditional division.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06-F1. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary

namespace MindUploadingTheory

theorem boundary_bayes_risk_and_attainment
    {B Q W O A : Type} [Fintype W] [Fintype O] [Fintype A]
    [Nonempty A] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a) (b : B) (q : Q) :
    mutBoundaryBayes m b q = mutBoundaryCellRisk m b q ∧
      ∃ d : O → A, mutBoundaryExpected m b q d = mutBoundaryCellRisk m b q ∧
        ∀ d' : O → A, mutBoundaryExpected m b q d ≤ mutBoundaryExpected m b q d' := by sorry

end MindUploadingTheory
