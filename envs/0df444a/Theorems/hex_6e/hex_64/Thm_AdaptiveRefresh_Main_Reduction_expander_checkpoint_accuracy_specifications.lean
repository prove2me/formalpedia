-- Prove2me | Theorems.hex_6e.hex_64.Thm_AdaptiveRefresh_Main_Reduction_expander_checkpoint_accuracy_specifications
-- name    : AdaptiveRefresh.Main.Reduction.expander_checkpoint_accuracy_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:28:03.76772+00:00
-- url     : https://prove2.me/theorems/6e64b500-091d-517a-a569-3ea1f7bf9709
-- title:
--   Additive-to-relative accuracy at an expander decomposition checkpoint
-- statement:
--   The additive guarantees for child outputs imply relative accuracy for their contracted union, together with edge support and the combined output size bound.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e3.hex_dd.Def_AdaptiveRefresh_Main_Reduction_CheckpointAccuracy

set_option autoImplicit false
open Matrix SpectralSparsify.Sampling
open scoped RealInnerProductSpace

namespace AdaptiveRefresh.Main.Reduction

theorem expander_checkpoint_accuracy_specifications :
  (∀ (n : ℕ) (G H : Graph) (x : Fin n → ℝ),
    |weightedEnergy n H x - weightedEnergy n G x| ≤
      opNorm (laplacian n H - laplacian n G) * ∑ v, x v ^ 2) ∧
  (∀ {n : ℕ} {G H : Graph} {ε gap : ℝ}
    (hε : 0 ≤ ε) (hG : ValidGraph n G) (hH : ReweightedSubgraph n G H)
    (active : Fin n → Bool)
    (hActive : ∀ e ∈ G, ∃ (hu : e.u < n) (hv : e.v < n),
      active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true)
    (hPoincare : ∀ x : Fin n → ℝ, ∃ a : ℝ,
      gap * (∑ v, (centeredOn active x a v) ^ 2) ≤ weightedEnergy n G x)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * gap),
    SpectralApprox n ε G H) ∧
  (∀ {n : ℕ} {G H : Graph}
    {φ ε minDegree : ℝ} (hφ : 0 ≤ φ) (hε : 0 ≤ ε) (hG : ValidGraph n G)
    (hH : ReweightedSubgraph n G H) (hExp : Expander n φ G)
    (hMin : ∀ v : Fin n, 0 < degree n G v → minDegree ≤ degree n G v)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * (φ ^ 2 / 2 * minDegree)),
    SpectralApprox n ε G H) ∧
  (∀ {C φ ε : ℝ} (p : ExpanderPiece) (H : Graph)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε)
    (hLive : ValidGraph p.parent.length p.live)
    (hDegrees : PieceDegrees C φ p) (hExp : Expander p.parent.length φ p.live)
    (hSub : ReweightedSubgraph p.parent.length p.live H)
    (hAdd : opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree p.parent.length p.birth),
    SpectralApprox p.parent.length ε p.live H) ∧
  (∀ {C φ ε A : ℝ} {n m : ℕ} {G : Graph}
    (batches : List PieceBatch) (childOutput : PieceBatch → Graph)
    (hG : ValidGraph n G) (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hDecomp : ValidDecomposition C φ n m G (batches.map PieceBatch.checkpoint))
    (hChild : ∀ b ∈ batches,
      ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
      opNorm (laplacian b.checkpoint.parent.length (childOutput b) -
        laplacian b.checkpoint.parent.length b.checkpoint.live) ≤
        (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree b.checkpoint.parent.length b.checkpoint.birth ∧
      ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length),
    let H := batches.flatMap fun b => contractPiece b.checkpoint (childOutput b)
    ReweightedSubgraph n G H ∧ SpectralApprox n ε G H ∧
      (H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3)) := by sorry

end AdaptiveRefresh.Main.Reduction
