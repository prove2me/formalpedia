-- Prove2me | Theorems.hex_72.hex_ec.Thm_MindUploadingTheory_fisher_information_loss_identity
-- name    : MindUploadingTheory.fisher_information_loss_identity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:58:45.899522+00:00
-- url     : https://prove2.me/theorems/72ece1a6-ec6f-5b62-a24d-f3cf8b3a00ae
-- title:
--   Exact Fisher information loss and equality criterion
-- statement:
--   For a strictly positive finite law, a zero-sum tangent, and a fixed stochastic channel with strictly positive output probabilities, the loss in Fisher information equals the joint-law weighted residual-score square. Equality holds exactly when the input score agrees with the output score on every positive channel edge.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), selected and explicitly specified extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact finite-model scope is stated in this proposal; no full-paper formalization is claimed.

import Definitions.hex_30.hex_fd.Def_MUT_FisherGeometry
open scoped BigOperators

open scoped BigOperators
namespace MindUploadingTheory
open LeanPool.CencovPetz
theorem fisher_information_loss_identity {X Y : Type} [Fintype X] [Fintype Y]
    (p : Simplex X) (q : Simplex Y)
    (v : tangentSpace X) (w : tangentSpace Y) (K : X → Y → ℝ)
    (hK : ∀ x, IsFiniteLaw (K x))
    (hq : ∀ y, q.p y = finiteChannelOutput p.p K y)
    (hw : ∀ y, ((w : Y → ℝ) y) = finiteChannelOutput (fun x => ((v : X → ℝ) x)) K y) :
    fisherBilin p v v - fisherBilin q w w =
      ∑ x, ∑ y, p.p x * K x y * (((v : X → ℝ) x) / p.p x - ((w : Y → ℝ) y) / q.p y)^2
    ∧ (fisherBilin q w w = fisherBilin p v v ↔
      ∀ x y, 0 < K x y → ((v : X → ℝ) x) / p.p x = ((w : Y → ℝ) y) / q.p y) := by sorry
end MindUploadingTheory
