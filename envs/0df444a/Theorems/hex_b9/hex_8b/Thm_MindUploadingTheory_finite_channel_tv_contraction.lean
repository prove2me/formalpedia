-- Prove2me | Theorems.hex_b9.hex_8b.Thm_MindUploadingTheory_finite_channel_tv_contraction
-- name    : MindUploadingTheory.finite_channel_tv_contraction
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:48:49.275644+00:00
-- url     : https://prove2.me/theorems/b98b43c5-f52c-5655-a67d-269a60c26aed
-- title:
--   Processing a finite observation cannot increase total variation
-- statement:
--   For two normalized nonnegative finite observation laws and the same normalized stochastic channel applied to either, the total variation between output laws is at most the original total variation. Any randomness introduced by the channel has the same conditional distribution given the observation in both models.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K02 proof context; K06 observation projection; standard finite data-processing inequality. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . This proposal explicitly selects the finite-alphabet formulation.

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Topology.MetricSpace.Basic

open scoped BigOperators

namespace MindUploadingTheory

theorem finite_channel_tv_contraction
    {X Y : Type} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (K : X → Y → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hK : ∀ x, IsFiniteLaw (K x)) :
    finiteTV (finiteChannelOutput p K) (finiteChannelOutput q K) ≤ finiteTV p q := by sorry

end MindUploadingTheory
