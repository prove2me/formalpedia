-- Prove2me | Theorems.hex_63.hex_b3.Thm_MindUploadingTheory_rate_network_global_solution
-- name    : MindUploadingTheory.rate_network_global_solution
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:04:49.553464+00:00
-- url     : https://prove2.me/theorems/63b3eb18-6093-54fb-9615-a67631a6d9ae
-- title:
--   Every cube initial state has a unique global forward trajectory
-- statement:
--   For positive time constant and a globally Lipschitz gain in [0,1], every finite network and cube initial state admit a unique forward solution that remains in the cube. Uniqueness is only claimed for nonnegative time; the zero-neuron case is allowed.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Definitions.hex_78.hex_41.Def_MUT_RateNetwork
open scoped BigOperators

namespace MindUploadingTheory

theorem rate_network_global_solution (n : ℕ)
    (tau L : ℝ) (htau : 0 < tau) (hL : 0 ≤ L)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (sigma : ℝ → ℝ)
    (hsigma : ∀ s, 0 ≤ sigma s ∧ sigma s ≤ 1)
    (hLip : ∀ s t, |sigma s - sigma t| ≤ L * |s-t|)
    (x0 : Fin n → ℝ) (hx0 : InRateCube x0) :
    ∃ x : ℝ → Fin n → ℝ,
      IsRateTrajectory tau W b sigma x ∧ x 0 = x0 ∧
      (∀ t, 0 ≤ t → InRateCube (x t)) ∧
      (∀ y, IsRateTrajectory tau W b sigma y → y 0 = x0 →
        ∀ t, 0 ≤ t → y t = x t) := by sorry

end MindUploadingTheory
