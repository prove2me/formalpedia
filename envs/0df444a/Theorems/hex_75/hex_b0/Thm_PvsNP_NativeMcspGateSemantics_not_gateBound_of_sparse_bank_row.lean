-- Prove2me | Theorems.hex_75.hex_b0.Thm_PvsNP_NativeMcspGateSemantics_not_gateBound_of_sparse_bank_row
-- name    : PvsNP.NativeMcspGateSemantics.not_gateBound_of_sparse_bank_row
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:58:51.997762+00:00
-- url     : https://prove2.me/theorems/75b0107c-4861-4eed-8a56-cd76549d3298
-- title:
--   A sparse disagreement in one cofactor row certifies a native circuit lower bound
-- statement:
--   Suppose one cofactor over the payload coordinates requires at least q gates, where q is at least two. Fix one payload assignment and compare every cofactor value at that assignment with the hard reference cofactor value. If at least one differs but all disagreements lie among fewer than 2 to the power k minus (s minus q) selector assignments, using natural subtraction, then the full table needs more than s native gates. Here k is the number of selector coordinates.
-- source:
--   Native near-saturation and the Boolean junta distance floor, PvsNPMcspSparseBankRepair.lean.

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

theorem PvsNP.NativeMcspGateSemantics.not_gateBound_of_sparse_bank_row {n k m s q : ℕ} (positive : 2 ≤ q)
    (split : Fin n ≃ Fin k ⊕ Fin m) (pin : Fin k → Bool) {f : Table n}
    (tight : ¬ gateBound (cofactor split pin f) (q-1))
    (u : Fin m → Bool) (unread : Finset (Fin k → Bool))
    (few : unread.card < (2 : ℕ) ^ (k - (s-q)))
    (same : ∀ a, a ∉ unread → cofactor split a f u = cofactor split pin f u)
    (changed : ∃ a, cofactor split a f u ≠ cofactor split pin f u) : ¬ gateBound f s := by sorry
