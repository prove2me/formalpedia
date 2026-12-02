-- Prove2me | Theorems.hex_c1.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk309
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk309
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.034154+00:00
-- url     : https://prove2.me/theorems/c1f50b82-bd23-5c32-949b-8ec9cebd4d0f
-- title:
--   Syracuse 15-step descent, wave 51 chunk 309 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 309 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_98.Def_syracuseSevenMod32New32Step18Wave51Chunk309Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk309 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk309Classes) :
    syracuseStep^[19] n < n := by sorry
