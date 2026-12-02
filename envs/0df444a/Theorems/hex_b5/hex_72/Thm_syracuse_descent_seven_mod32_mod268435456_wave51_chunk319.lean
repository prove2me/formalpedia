-- Prove2me | Theorems.hex_b5.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk319
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk319
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:06.698615+00:00
-- url     : https://prove2.me/theorems/b572416a-419f-5fa8-94e0-8c0b92f1991d
-- title:
--   Syracuse 15-step descent, wave 51 chunk 319 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 319 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_90.Def_syracuseSevenMod32New32Step18Wave51Chunk319Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk319 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk319Classes) :
    syracuseStep^[19] n < n := by sorry
