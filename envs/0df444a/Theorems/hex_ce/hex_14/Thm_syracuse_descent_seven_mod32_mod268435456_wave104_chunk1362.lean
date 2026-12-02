-- Prove2me | Theorems.hex_ce.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1362
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1362
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:02.938911+00:00
-- url     : https://prove2.me/theorems/ce140688-81c1-5616-930a-6dbfe9146b20
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1362 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1362 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_33.hex_e6.Def_syracuseSevenMod32New32Step18Wave104Chunk1362Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1362 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1362Classes) :
    syracuseStep^[19] n < n := by sorry
