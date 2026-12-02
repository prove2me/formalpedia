-- Prove2me | Theorems.hex_b0.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk895
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk895
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.822178+00:00
-- url     : https://prove2.me/theorems/b064a222-f34f-56ee-a272-0ff03ff39dfb
-- title:
--   Syracuse 15-step descent, wave 80 chunk 895 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 895 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_c8.Def_syracuseSevenMod32New32Step18Wave80Chunk895Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk895 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk895Classes) :
    syracuseStep^[19] n < n := by sorry
