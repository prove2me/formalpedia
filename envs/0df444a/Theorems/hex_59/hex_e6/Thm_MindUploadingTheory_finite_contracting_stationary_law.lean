-- Prove2me | Theorems.hex_59.hex_e6.Thm_MindUploadingTheory_finite_contracting_stationary_law
-- name    : MindUploadingTheory.finite_contracting_stationary_law
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:07:57.058844+00:00
-- url     : https://prove2.me/theorems/59e6a79a-aa5c-5f7a-9c0b-35cad4362190
-- title:
--   Strict row contraction yields a unique stationary law and a mixing bound
-- statement:
--   A nonempty finite kernel with pairwise row distance bounded by rho<1 has exactly one probability stationary law and a geometric mixing bound for every initial law and all natural times, including time zero.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_ea.hex_a0.Def_MUT_LongRunLaws
open scoped BigOperators

namespace MindUploadingTheory

theorem finite_contracting_stationary_law {X : Type} [Fintype X] [Nonempty X]
    (P : X → X → ℝ) (rho : ℝ) (hrho : 0 ≤ rho ∧ rho < 1)
    (hP : ∀ x, IsFiniteLaw (P x))
    (hrows : ∀ x y, finiteTV (P x) (P y) ≤ rho) :
    ∃ pi : X → ℝ, IsFiniteStationary P pi ∧
      (∀ nu, IsFiniteStationary P nu → nu = pi) ∧
      (∀ mu, IsFiniteLaw mu → ∀ t : ℕ,
        finiteTV (iterateFiniteKernel P mu t) pi ≤ rho^t * finiteTV mu pi) := by sorry

end MindUploadingTheory
