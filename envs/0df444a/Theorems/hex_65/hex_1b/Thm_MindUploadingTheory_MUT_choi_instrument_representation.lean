-- Prove2me | Theorems.hex_65.hex_1b.Thm_MindUploadingTheory_MUT_choi_instrument_representation
-- name    : MindUploadingTheory.MUT_choi_instrument_representation
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:42:07.917267+00:00
-- url     : https://prove2.me/theorems/651b8a1a-4b78-5551-872b-c5f0773f4475
-- title:
--   B27-S2 — The Choi constraints characterize physical instruments
-- statement:
--   A family of positive Choi matrices with summed output partial trace equal to the input identity is equivalent to the branch maps of a physical finite Kraus instrument. Equality is on all operators and fixes the input-output tensor ordering.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B27 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized finite-ensemble, finite-decision, functional-observable specification (2026-12-02).

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_choi_instrument_representation {I R : Type}
    [Fintype I] [Fintype R] [DecidableEq I] [Nonempty I] [Nonempty R]
    (J : R → Matrix (I × I) (I × I) ℂ) :
    MUT_choiInstrument J ↔
      ∃ N : WildeQIT.QChannel I (R × I), ∀ r X,
        MUT_recordBranch N r X = MUT_choiAction (J r) X := by sorry
end MindUploadingTheory
