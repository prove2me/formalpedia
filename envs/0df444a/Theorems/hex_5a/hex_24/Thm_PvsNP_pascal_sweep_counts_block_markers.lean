-- Prove2me | Theorems.hex_5a.hex_24.Thm_PvsNP_pascal_sweep_counts_block_markers
-- name    : PvsNP.pascal_sweep_counts_block_markers
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:18:27.489128+00:00
-- url     : https://prove2.me/theorems/5a245546-bc68-5427-827b-34a809f90729
-- title:
--   A Pascal sweep measures parity of block markers
-- statement:
--   A binary tape has 2^k consecutive blocks of width 2^l, each with one marked offset. After 2^l (2^k-1) steps of the fixed additive rule that XORs each cell and its left neighbor, the cell at that time plus the target offset equals the parity of the input blocks marked at the target offset.
-- source:
--   Characteristic-two Frobenius and the geometric sum, applied to block-organized finite input words.

import Mathlib

theorem PvsNP.pascal_sweep_counts_block_markers (l k target : ℕ) (offsets : List ℕ)
    (length : offsets.length = 2 ^ k)
    (bounded : ∀ a ∈ offsets, a < 2 ^ l)
    (targetBound : target < 2 ^ l) :
    let X : Polynomial (ZMod 2) := Polynomial.X
    let initial := offsets.foldr (fun a tail => X ^ a + X ^ (2 ^ l) * tail) 0
    ((1 + X) ^ (2 ^ l * (2 ^ k - 1)) * initial).coeff (2 ^ l * (2 ^ k - 1) + target) =
      (offsets.count target : ZMod 2) := by sorry
