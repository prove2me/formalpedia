-- Prove2me | Theorems.hex_be.hex_ed.Thm_SimplifiedQWR_claim_3_6
-- name    : SimplifiedQWR.claim_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:43.391754+00:00
-- url     : https://prove2.me/theorems/beed3bc2-1892-57bf-90f8-c737f8a4891f
-- title:
--   Claim 3.6: an effective local leaf swap needs two children at the root and acts as a swap, a rotation, or at most 6 such moves
-- statement:
--   Let a tree be given by an injective labelling of its leaves by binary strings of length $\ell$, and let $s$ be a node with $|s|+2\le\ell$. Consider the local leaf swap at $s$, which exchanges the two coordinates after $s$ in every label with prefix $s$. If the swap changes the effective tree (unary chains contracted), then
--
--   1. the root $s$ has both a left child $s0$ and a right child $s1$, and
--   2. the effective subtree rooted at $s$ after the swap is obtained from the one before by swapping the two children of its root, by a tree rotation at its root, or by a combination of at most $6$ swaps and tree rotations.
--
--   This is the case analysis that allows the cone gadgets of Figure 9 to implement every effective leaf swap with bounded degree.
--
--   Differences from the source:
--   - reading: "effective" local leaf swap; "on the effective tree, the operation ..." → the effective tree of the whole tree changes; the operation is compared on the effective subtree rooted at s; reason: the swap only changes labels with prefix s
--   - reading: "tree rotation as shown in Figure 8" → a left or right rotation at the root of the subtree; reason: Figure 8 shows a single rotation
--   - encoding: labels of a tree → labels of a common length ℓ; reason: the labels ℓ_t(e) of Definition 3.5 all have length m + n
-- source:
--   Hsieh, Li, Lin, Simplified Quantum Weight Reduction with Optimal Bounds, arXiv:2510.09601v2, Claim 3.6 (in the proof of Lemma 3.2), p. 17; Definitions 3.3-3.4 p. 16

import Mathlib
import Definitions.hex_fe.hex_e5.Def_SimplifiedQWR_Trees

open Matrix
open scoped Classical

namespace SimplifiedQWR

/-- Claim 3.6 (in the proof of Lemma 3.2; arXiv:2510.09601v2, p. 17). If the local leaf swap at
the node `s` changes the effective tree, then `s` has both children, and on the effective subtree
rooted at `s` the operation is a swap of the two children of the root, a tree rotation at the
root, or a combination of at most `6` swaps and tree rotations. -/
theorem claim_3_6 {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} (lab : ι → Fin ℓ → Bool)
    (hlab : Function.Injective lab) (s : List Bool) (hs : s.length + 2 ≤ ℓ)
    (heff : effTree (localSwap lab s) ≠ effTree lab) :
    (IsNode lab (s ++ [false]) ∧ IsNode lab (s ++ [true])) ∧
    ∃ t t' : PTree ι, effSub lab s = some t ∧ effSub (localSwap lab s) s = some t' ∧
      (PTree.swapRoot t = some t' ∨ PTree.rotLeft t = some t' ∨ PTree.rotRight t = some t' ∨
        ∃ ops : List TreeOp, ops.length ≤ 6 ∧ TreeOp.applyList ops t = some t') := by sorry

end SimplifiedQWR
