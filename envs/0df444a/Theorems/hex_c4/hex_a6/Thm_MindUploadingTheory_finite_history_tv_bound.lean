-- Prove2me | Theorems.hex_c4.hex_a6.Thm_MindUploadingTheory_finite_history_tv_bound
-- name    : MindUploadingTheory.finite_history_tv_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:49:00.01384+00:00
-- url     : https://prove2.me/theorems/c4a60092-0501-5f44-a533-d204541a9a84
-- title:
--   Uniform local error controls the entire finite observation path
-- statement:
--   For any finite state and observation alphabets, two normalized history-dependent processes with initial TV at most δ₀ and conditional next-state TV at most δ for every identical history have observed trajectory TV over T transitions at most 1−(1−δ₀)(1−δ)^T, hence at most δ₀+Tδ. Both local bounds lie in [0,1]; T=0 is allowed. Common history-dependent control can be incorporated into the kernels; average training error is not the required uniform hypothesis.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K06; finite alphabet, history-kernel formulation. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . This proposal explicitly selects the finite-alphabet formulation.

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Topology.MetricSpace.Basic

open scoped BigOperators

namespace MindUploadingTheory

theorem finite_history_tv_bound
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ ν : X → ℝ) (P Q : List X → X → ℝ) (o : X → Y)
    (δ₀ δ : ℝ) (T : ℕ)
    (hμ : IsFiniteLaw μ) (hν : IsFiniteLaw ν)
    (hP : ∀ h, IsFiniteLaw (P h)) (hQ : ∀ h, IsFiniteLaw (Q h))
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hinit : finiteTV μ ν ≤ δ₀)
    (hlocal : ∀ h, finiteTV (P h) (Q h) ≤ δ) :
    finiteTV (finiteObservedPath μ P o T) (finiteObservedPath ν Q o T)
      ≤ 1 - (1 - δ₀) * (1 - δ) ^ T ∧
    1 - (1 - δ₀) * (1 - δ) ^ T ≤ δ₀ + T * δ := by sorry

end MindUploadingTheory
