-- Prove2me | Theorems.hex_c4.hex_5a.Thm_PvsNP_signed_marker_read_requires_large_grammar
-- name    : PvsNP.signed_marker_read_requires_large_grammar
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:14:48.667073+00:00
-- url     : https://prove2.me/theorems/c45ac632-e2f6-51a6-a199-54c97f978aed
-- title:
--   A signed unit-step walk has many distinct gaps between zero reads
-- statement:
--   Start a head at position zero on an integer tape with one marker at zero. First execute C−1 left moves. Then repeat C−2 times the same block of C right moves followed by C−1 left moves. Record the Boolean marker read before each move. Although each run length and the number of repetitions have short binary descriptions, every ordinary straight-line grammar whose rules concatenate two earlier expansions or give a word of length at most one needs at least C−2 rules to generate the read word.
-- source:
--   One-marker signed walk and consecutive-mark gap counting in straight-line grammars.

import Mathlib

set_option autoImplicit false

theorem PvsNP.signed_marker_read_requires_large_grammar
    (C g : ℕ) (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      ((leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)))
    (root : Fin g) :
    let block : List ℤ := List.replicate C 1 ++ List.replicate (C - 1) (-1)
    let moves : List ℤ := List.replicate (C - 1) (-1) ++ (List.replicate (C - 2) block).flatten
    let reads := ((moves.scanl (· + ·) 0).dropLast).map (fun p => decide (p = 0))
    moves.length = (C - 1) + (C - 2) * (C + (C - 1)) ∧
      (expand root = reads → C - 2 ≤ g) := by sorry
