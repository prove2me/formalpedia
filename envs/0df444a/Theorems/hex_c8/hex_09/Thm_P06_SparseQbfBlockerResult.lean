-- Prove2me | Theorems.hex_c8.hex_09.Thm_P06_SparseQbfBlockerResult
-- name    : P06_SparseQbfBlockerResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:42:32.701127+00:00
-- url     : https://prove2.me/theorems/c809ee47-93e1-5951-bbf0-b13da46f5fb5
-- title:
--   First-occurrence compression preserves quantified CNF falsity and yields an equivalent table blocker
-- statement:
--   Let x ≤ w and let every variable label of a finite CNF be below w. The first x variables are existential and the rest universal. If L is the number of literal occurrences, put X = L+1 and W = 2L+1. Rename each occurring label i using its first zero-based occurrence t in clause order: t if i < x, otherwise X+t. This map is injective on occurring labels, preserves the quantifier block and gives labels below W. Some existential assignment makes the original CNF false for every universal extension if and only if this holds for the renamed CNF with prefix (W,X). Equivalently, a set of at most W+X labels conflicts with every root-to-poison run in the normalized table for the renamed CNF. Either original quantifier block may be empty.
-- source:
--   First-occurrence compression and assignment transport, composed with the first equivalence of the public P06_EncodedQbfBlockerResult.

import Definitions.hex_ba.hex_cc.Def_P06_SparseQbfBlockerModel
open SparseBlocker QueryDAG.FiniteGridChecker

theorem P06_SparseQbfBlockerResult (c : CNF) (w x : Nat) (hxw : x ≤ w)
    (hv : ∀ i ∈ labels c, i < w) : SparseBlocker.Statement c w x hxw := by sorry
