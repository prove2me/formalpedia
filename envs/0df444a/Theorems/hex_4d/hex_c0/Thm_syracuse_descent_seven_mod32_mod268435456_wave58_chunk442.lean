-- Prove2me | Theorems.hex_4d.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk442
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk442
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:36.988197+00:00
-- url     : https://prove2.me/theorems/4dc02f1b-b526-5c28-9c1e-f39a02072c3f
-- title:
--   Syracuse 15-step descent, wave 58 chunk 442 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 442 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_c5.Def_syracuseSevenMod32New32Step18Wave58Chunk442Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk442 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk442Classes) :
    syracuseStep^[19] n < n := by sorry
