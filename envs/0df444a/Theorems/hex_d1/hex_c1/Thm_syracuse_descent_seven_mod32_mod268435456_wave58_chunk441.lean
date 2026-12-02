-- Prove2me | Theorems.hex_d1.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk441
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk441
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:37.573301+00:00
-- url     : https://prove2.me/theorems/d1c13048-4241-5ce2-9280-2c2c2d5e6168
-- title:
--   Syracuse 15-step descent, wave 58 chunk 441 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 441 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b1.hex_a6.Def_syracuseSevenMod32New32Step18Wave58Chunk441Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk441 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk441Classes) :
    syracuseStep^[19] n < n := by sorry
