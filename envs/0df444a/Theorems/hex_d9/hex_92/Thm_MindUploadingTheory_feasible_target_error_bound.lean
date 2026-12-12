-- Prove2me | Theorems.hex_d9.hex_92.Thm_MindUploadingTheory_feasible_target_error_bound
-- name    : MindUploadingTheory.feasible_target_error_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:47:00.398993+00:00
-- url     : https://prove2.me/theorems/d992e9f9-bb46-5dbb-b454-46af2bfea22e
-- title:
--   Noise and residual bounds for feasible reconstruction
-- statement:
--   If the joint separation condition holds with c>0, the true measurement is within ε≥0 of the observed datum and a feasible reconstructed state's measurement is within η≥0 of the same datum, its target error is at most (ε+η)/c. In particular η=ε gives 2ε/c; existence of a feasible reconstruction is not asserted.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D01-L2; residual comparison. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.Topology.MetricSpace.Basic

namespace MindUploadingTheory

theorem feasible_target_error_bound
    {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (g : X → Y) (h : X → Z) (c ε η : ℝ)
    (hc : 0 < c) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hsep : ∀ x x' : X, c * dist (h x) (h x') ≤ dist (g x) (g x'))
    (x xhat : X) (y : Y)
    (hnoise : dist (g x) y ≤ ε)
    (hresidual : dist (g xhat) y ≤ η) :
    dist (h xhat) (h x) ≤ (ε + η) / c := by sorry

end MindUploadingTheory
