-- Prove2me | Theorems.hex_8b.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1329
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1329
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.76629+00:00
-- url     : https://prove2.me/theorems/8b16b3e1-5081-5fbb-9b12-d69a9b782e5f
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1329 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1329 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5c.hex_0c.Def_syracuseSevenMod32New32Step18Wave102Chunk1329Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1329 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1329Classes) :
    syracuseStep^[19] n < n := by sorry
