-- Prove2me | Theorems.hex_9c.hex_54.Thm_MindUploadingTheory_boundary_observation_refinement
-- name    : MindUploadingTheory.boundary_observation_refinement
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:34.164359+00:00
-- url     : https://prove2.me/theorems/9c5478a9-1024-5cf7-82ad-72fa08ca808d
-- title:
--   Keeping a finer external observation cannot raise optimal task risk
-- statement:
--   If one candidate observation deterministically reconstructs another, its optimal risk is no larger for every declared task. Costs need not follow the same order, so this is not by itself an optimal-boundary theorem.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06-F2. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary

namespace MindUploadingTheory

theorem boundary_observation_refinement
    {B Q W O A : Type} [Fintype W] [Fintype O] [Fintype A] [Nonempty A]
    (m : MUTBoundaryModel B Q W O A)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a)
    (b c : B) (forget : O → O)
    (hobs : ∀ w, m.observe b w = forget (m.observe c w)) (q : Q) :
    mutBoundaryBayes m c q ≤ mutBoundaryBayes m b q := by sorry

end MindUploadingTheory
