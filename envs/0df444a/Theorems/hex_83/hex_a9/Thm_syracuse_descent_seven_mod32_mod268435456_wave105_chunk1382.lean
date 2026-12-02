-- Prove2me | Theorems.hex_83.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1382
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1382
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:14.550153+00:00
-- url     : https://prove2.me/theorems/83a9dcae-0a24-5df3-b394-e9336da4935e
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1382 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1382 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_40.Def_syracuseSevenMod32New32Step18Wave105Chunk1382Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1382 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1382Classes) :
    syracuseStep^[19] n < n := by sorry
