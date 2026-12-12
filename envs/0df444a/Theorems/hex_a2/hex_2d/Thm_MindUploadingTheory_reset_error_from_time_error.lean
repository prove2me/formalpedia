-- Prove2me | Theorems.hex_a2.hex_2d.Thm_MindUploadingTheory_reset_error_from_time_error
-- name    : MindUploadingTheory.reset_error_from_time_error
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:50:20.628412+00:00
-- url     : https://prove2.me/theorems/a22d3503-66de-556c-b77c-c274d74d0b00
-- title:
--   Reset error from state and event-time errors
-- statement:
--   A reset map with Lipschitz constant LR≥0 maps a state approximation error ε≥0 and timing error η≥0 into reset error at most LR(ε+Vη), provided the reference trajectory moves at most V times the time difference between the two event times, with V≥0. This is a one-event propagation statement.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D05-L2; one-reset error propagation. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.Topology.MetricSpace.Basic

namespace MindUploadingTheory

theorem reset_error_from_time_error
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (x z : ℝ → X) (R : X → Y)
    (LR V ε η t s : ℝ)
    (hLR : 0 ≤ LR) (hV : 0 ≤ V) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hR : ∀ a b : X, dist (R a) (R b) ≤ LR * dist a b)
    (hspeed : dist (x s) (x t) ≤ V * |s - t|)
    (hstate : dist (z s) (x s) ≤ ε) (htime : |s - t| ≤ η) :
    dist (R (z s)) (R (x t)) ≤ LR * (ε + V * η) := by sorry

end MindUploadingTheory
