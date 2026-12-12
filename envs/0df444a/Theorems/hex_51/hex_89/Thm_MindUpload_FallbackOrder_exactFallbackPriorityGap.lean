-- Prove2me | Theorems.hex_51.hex_89.Thm_MindUpload_FallbackOrder_exactFallbackPriorityGap
-- name    : MindUpload.FallbackOrder.exactFallbackPriorityGap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T04:31:18.677518+00:00
-- url     : https://prove2.me/theorems/5189cb59-2c9d-5751-bb52-71c088ef97cb
-- title:
--   Exact accuracy differences between priority orders of two abstaining decoders
-- statement:
--   Two decoders can either predict a label or abstain on each window of one evaluation sample. Decoder 1 alone decides on $A$ windows, decoder 2 alone decides on $B$ windows, and both decide on $O$ windows, where $A,B,O$ are nonnegative counts. Their separate totals of correct decisions are $C_1,C_2$. A paired audit on the shared windows retains only the count $D$ on which exactly one decoder was correct; it does not say which decoder was correct. This is a disagreement in correctness, not necessarily a disagreement between two predicted labels.
--
--   A priority policy follows its first decoder whenever that decoder decides, otherwise it uses the other. Both priorities decide on the same union of windows. For a proposed signed difference $\delta$ in correct counts (decoder 1 first minus decoder 2 first), put $p=(D+\delta)/2$ and $q=(D-\delta)/2$. Prove that the difference is possible precisely when $0\le D\le O$, $-D\le\delta\le D$, $D+\delta$ is even, and
--   $$
--   \max(0,C_1-p-A,C_2-q-B)\le\min(O-D,C_1-p,C_2-q).
--   $$
--   The formal statement represents the unknown number of jointly correct windows by $j$ and the numbers correct on exclusive windows by $a,b$. No assumptions about independence are made. This compares priority policies on the same windows, not a new sample; the result does not recover individual labels or generalize beyond the evaluation.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Tactic.Ring

namespace MindUpload.FallbackOrder

theorem exactFallbackPriorityGap
    (A B O D CA CB delta : ℤ) :
    let p := (D+delta)/2
    let q := (D-delta)/2
    (∃ p' q' j a b : ℤ,
      0 ≤ p' ∧ 0 ≤ q' ∧ 0 ≤ j ∧ j+p'+q' ≤ O ∧
      0 ≤ a ∧ a ≤ A ∧ 0 ≤ b ∧ b ≤ B ∧
      p'+q'=D ∧ p'-q'=delta ∧ j+p'+a=CA ∧ j+q'+b=CB) ↔
    0 ≤ D ∧ D ≤ O ∧ -D ≤ delta ∧ delta ≤ D ∧ (D+delta)%2=0 ∧
      max 0 (max (CA-p-A) (CB-q-B)) ≤ min (O-D) (min (CA-p) (CB-q))
      ∧ 0 ≤ A ∧ 0 ≤ B := by sorry

end MindUpload.FallbackOrder
