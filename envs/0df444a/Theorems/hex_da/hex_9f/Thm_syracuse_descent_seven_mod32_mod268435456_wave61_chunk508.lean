-- Prove2me | Theorems.hex_da.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk508
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk508
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.499857+00:00
-- url     : https://prove2.me/theorems/da9ffed9-0748-53f6-b0bc-9c1d5fe8d07c
-- title:
--   Syracuse 15-step descent, wave 61 chunk 508 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 508 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_da.Def_syracuseSevenMod32New32Step18Wave61Chunk508Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk508 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk508Classes) :
    syracuseStep^[19] n < n := by sorry
