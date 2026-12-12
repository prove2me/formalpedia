-- Prove2me | Theorems.hex_97.hex_29.Thm_MindUploadingTheory_MUT_erasure_partition_identity
-- name    : MindUploadingTheory.MUT_erasure_partition_identity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:33:21.199336+00:00
-- url     : https://prove2.me/theorems/97296712-236f-5b3f-991a-0ae2b9802b20
-- title:
--   B22-S1 — Exact information discarded by a retained output
-- statement:
--   Under a nonnegative normalized finite input law, the erased entropy H(X)-H(f(X)) is nonnegative and equals the explicit conditional-entropy sum over the fibers of f. Zero-probability input points contribute zero.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized conditional specification dated 2026-12-02; the restrictions and additional assumptions are stated explicitly. Source problem B22.

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
open scoped BigOperators

namespace MindUploadingTheory
theorem MUT_erasure_partition_identity {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (f : X → Y) :
    0 ≤ MUT_erasedBits p f ∧
    MUT_erasedBits p f =
      -(∑ x, p x * Real.log (p x / MUT_pushLaw p f (f x))) / Real.log 2 := by sorry
end MindUploadingTheory
