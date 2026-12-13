-- Prove2me | Theorems.hex_d2.hex_23.Thm_MindUploadingTheory_MUT_channel_to_classical_kernel
-- name    : MindUploadingTheory.MUT_channel_to_classical_kernel
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:37:23.346469+00:00
-- url     : https://prove2.me/theorems/d2233038-e23a-5bc9-ba84-be05f7db7d87
-- title:
--   B25-S1 — Physical channels induce normalized classical transitions
-- statement:
--   The transition entries obtained by feeding basis states through a genuine Kraus channel are nonnegative and row-normalized. Its dephased action on every real diagonal matrix is the corresponding classical matrix action.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B25 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Finite-dimensional, finite-time, task-relative specification (2026-12-02).

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
open scoped BigOperators Matrix

namespace MindUploadingTheory
theorem MUT_channel_to_classical_kernel {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] (N : WildeQIT.QChannel I I) :
    (∀ i j, 0 ≤ MUT_classicalKernel N i j) ∧
    (∀ i, ∑ j, MUT_classicalKernel N i j = 1) ∧
    (∀ p : I → ℝ, MUT_dephase (N.apply (MUT_diagonalLaw p)) =
      MUT_diagonalLaw (MUT_classicalStep N p)) := by sorry
end MindUploadingTheory
