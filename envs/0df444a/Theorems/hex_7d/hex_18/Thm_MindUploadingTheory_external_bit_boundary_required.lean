-- Prove2me | Theorems.hex_7d.hex_18.Thm_MindUploadingTheory_external_bit_boundary_required
-- name    : MindUploadingTheory.external_bit_boundary_required
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:48.636771+00:00
-- url     : https://prove2.me/theorems/7d18ae73-87dd-5a05-b7c4-96652216abde
-- title:
--   Below one half, access to the external bit is necessary
-- statement:
--   In the same explicit instance, the boundary retaining the external bit is optimal exactly for nonnegative tolerances strictly below one half. Negative tolerances are infeasible; at the equality boundary, the cheaper internal-only candidate wins.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06-F4. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary

namespace MindUploadingTheory

theorem external_bit_boundary_required (ε : ℝ) :
    mutBoundaryOptimal mutBinaryBoundary ε true ↔ 0 ≤ ε ∧ ε < (1 / 2 : ℝ) := by sorry

end MindUploadingTheory
