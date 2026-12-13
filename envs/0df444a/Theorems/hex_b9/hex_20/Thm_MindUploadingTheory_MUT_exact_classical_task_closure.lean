-- Prove2me | Theorems.hex_b9.hex_20.Thm_MindUploadingTheory_MUT_exact_classical_task_closure
-- name    : MindUploadingTheory.MUT_exact_classical_task_closure
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:37:34.89626+00:00
-- url     : https://prove2.me/theorems/b9202640-4dcd-5309-9049-999c58816e1e
-- title:
--   Exact classical closure for every finite intervention schedule
-- statement:
--   If every allowed step cannot turn off-diagonal input information into diagonal output information, the quantum run and the extracted classical stochastic chain have exactly equal populations and expectations of every real diagonal observable at every specified finite horizon. The initial density matrix may contain arbitrary coherences.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B25 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Finite-dimensional, finite-time, task-relative specification (2026-12-02).

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
open scoped BigOperators Matrix

namespace MindUploadingTheory
theorem MUT_exact_classical_task_closure {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (N : ℕ → WildeQIT.QChannel I I) (rho : Matrix I I ℂ)
    (hrho : WildeQIT.IsDensityOperator rho) (n : ℕ)
    (hclosed : ∀ t < n, ∀ sigma : Matrix I I ℂ,
      WildeQIT.IsDensityOperator sigma →
      MUT_dephase ((N t).apply sigma) =
        MUT_dephase ((N t).apply (MUT_dephase sigma))) :
    MUT_dephase (MUT_quantumRun N rho n) =
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) n) ∧
    (∀ m : I → ℝ,
      ∑ i, m i * MUT_populations (MUT_quantumRun N rho n) i =
        ∑ i, m i * MUT_classicalRun N (MUT_populations rho) n i) := by sorry
end MindUploadingTheory
