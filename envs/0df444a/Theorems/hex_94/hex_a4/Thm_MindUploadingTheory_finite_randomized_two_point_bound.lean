-- Prove2me | Theorems.hex_94.hex_a4.Thm_MindUploadingTheory_finite_randomized_two_point_bound
-- name    : MindUploadingTheory.finite_randomized_two_point_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:49:06.4018+00:00
-- url     : https://prove2.me/theorems/94a46034-c99d-5c65-ac03-f7f1abcf7c2e
-- title:
--   Two indistinguishable targets force randomized reconstruction error
-- statement:
--   For any two finite data laws p,q and two target points in a metric space, every reconstruction rule using a common finite randomized channel K and readout f has maximum expected distance loss at least half the target separation times one minus TV(p,q). The conclusion remains meaningful at target separation zero and TV equal to zero or one. Randomness correlated with the unknown model is excluded by the shared channel assumption.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K01 and K02; full finite randomized formulation. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . This proposal explicitly selects the finite-alphabet formulation.

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Topology.MetricSpace.Basic

open scoped BigOperators

namespace MindUploadingTheory

theorem finite_randomized_two_point_bound
    {D A Z : Type} [Fintype D] [Fintype A] [MetricSpace Z]
    (p q : D → ℝ) (K : D → A → ℝ) (f : A → Z) (z₀ z₁ : Z)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hK : ∀ d, IsFiniteLaw (K d)) :
    dist z₀ z₁ / 2 * (1 - finiteTV p q) ≤
      max (∑ d, ∑ a, p d * K d a * dist (f a) z₀)
          (∑ d, ∑ a, q d * K d a * dist (f a) z₁) := by sorry

end MindUploadingTheory
