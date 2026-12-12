-- Prove2me | Theorems.hex_83.hex_9b.Thm_MindUploadingTheory_channel_preserves_tangents
-- name    : MindUploadingTheory.channel_preserves_tangents
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:58:34.836986+00:00
-- url     : https://prove2.me/theorems/839b9e35-ff7f-55a8-909b-268282521049
-- title:
--   A stochastic observation maps tangents to tangents
-- statement:
--   A finite row-normalized stochastic channel preserves the zero-sum tangent condition.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), selected and explicitly specified extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact finite-model scope is stated in this proposal; no full-paper formalization is claimed.

import Definitions.hex_30.hex_fd.Def_MUT_FisherGeometry
open scoped BigOperators

namespace MindUploadingTheory

theorem channel_preserves_tangents {X Y : Type} [Fintype X] [Fintype Y]
    (v : X → ℝ) (K : X → Y → ℝ)
    (hK : ∀ x, IsFiniteLaw (K x)) (hv : ∑ x, v x = 0) :
    ∑ y, finiteChannelOutput v K y = 0 := by sorry

end MindUploadingTheory
