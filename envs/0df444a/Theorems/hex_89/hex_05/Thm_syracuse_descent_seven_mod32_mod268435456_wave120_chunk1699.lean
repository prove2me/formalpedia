-- Prove2me | Theorems.hex_89.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1699
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1699
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.964282+00:00
-- url     : https://prove2.me/theorems/8905825a-5d9a-5a71-82e8-69821d70067e
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1699 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1699 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_d0.Def_syracuseSevenMod32New32Step18Wave120Chunk1699Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1699 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1699Classes) :
    syracuseStep^[19] n < n := by sorry
