-- Prove2me | Theorems.hex_d7.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk381
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk381
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.504919+00:00
-- url     : https://prove2.me/theorems/d726bb93-fa2d-5fbd-8234-f7145ff96057
-- title:
--   Syracuse 15-step descent, wave 55 chunk 381 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 381 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_32.Def_syracuseSevenMod32New32Step18Wave55Chunk381Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk381 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk381Classes) :
    syracuseStep^[19] n < n := by sorry
