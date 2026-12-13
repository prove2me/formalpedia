-- Prove2me | Theorems.hex_76.hex_b1.Thm_MindUploadingTheory_MUT_approximate_classical_task_closure
-- name    : MindUploadingTheory.MUT_approximate_classical_task_closure
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:37:49.428196+00:00
-- url     : https://prove2.me/theorems/76b1190d-9039-533a-8635-142531373bf2
-- title:
--   B25-L2 — Quantitative classical closure and task-error accumulation
-- statement:
--   A uniform per-step bound on the trace norm of the population-detection defect yields a sum-of-defects bound at the final horizon, both for diagonal-state distance and every diagonal observable bounded in absolute value by one. Equal defects give n·delta. This task-specific hypothesis is weaker than a full diamond-norm replacement bound and is not a claim about arbitrary ancillary systems.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B25 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Finite-dimensional, finite-time, task-relative specification (2026-12-02).

import Definitions.hex_6b.hex_b7.Def_MUT_QuantumClassicalClosure
open scoped BigOperators Matrix

namespace MindUploadingTheory
theorem MUT_approximate_classical_task_closure {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (N : ℕ → WildeQIT.QChannel I I) (rho : Matrix I I ℂ)
    (hrho : WildeQIT.IsDensityOperator rho) (n : ℕ) (delta : ℕ → ℝ)
    (hdelta : ∀ t < n, 0 ≤ delta t)
    (hdefect : ∀ t < n, ∀ sigma : Matrix I I ℂ,
      WildeQIT.IsDensityOperator sigma →
      WildeQIT.traceNorm (MUT_dephase ((N t).apply sigma) -
        MUT_dephase ((N t).apply (MUT_dephase sigma))) ≤ delta t) :
    WildeQIT.traceNorm (MUT_dephase (MUT_quantumRun N rho n) -
      MUT_diagonalLaw (MUT_classicalRun N (MUT_populations rho) n)) ≤
        ∑ t ∈ Finset.range n, delta t
    ∧ (∀ m : I → ℝ, (∀ i, |m i| ≤ 1) →
      |(∑ i, m i * MUT_populations (MUT_quantumRun N rho n) i) -
        (∑ i, m i * MUT_classicalRun N (MUT_populations rho) n i)| ≤
          ∑ t ∈ Finset.range n, delta t) := by sorry
end MindUploadingTheory
