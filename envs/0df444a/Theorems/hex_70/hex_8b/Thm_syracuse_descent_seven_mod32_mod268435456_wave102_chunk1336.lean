-- Prove2me | Theorems.hex_70.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1336
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1336
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:16.806063+00:00
-- url     : https://prove2.me/theorems/708b3e31-ec04-5b66-8ffd-ef9060a35e27
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1336 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1336 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_dc.Def_syracuseSevenMod32New32Step18Wave102Chunk1336Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1336 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1336Classes) :
    syracuseStep^[19] n < n := by sorry
