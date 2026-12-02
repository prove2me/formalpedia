-- Prove2me | Theorems.hex_83.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1530
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1530
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.140686+00:00
-- url     : https://prove2.me/theorems/838067eb-43b3-5c7b-a9dc-e45fb56bb2b2
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1530 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1530 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_75.hex_96.Def_syracuseSevenMod32New32Step18Wave112Chunk1530Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1530 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1530Classes) :
    syracuseStep^[19] n < n := by sorry
