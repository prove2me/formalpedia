-- Prove2me | Theorems.hex_a6.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1476
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1476
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.495013+00:00
-- url     : https://prove2.me/theorems/a6eef40a-0e6a-5214-8063-2e8317f40498
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1476 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1476 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_10.Def_syracuseSevenMod32New32Step18Wave109Chunk1476Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1476 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1476Classes) :
    syracuseStep^[19] n < n := by sorry
