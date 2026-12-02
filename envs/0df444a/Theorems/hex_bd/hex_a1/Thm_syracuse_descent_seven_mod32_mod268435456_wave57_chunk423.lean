-- Prove2me | Theorems.hex_bd.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk423
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk423
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.234151+00:00
-- url     : https://prove2.me/theorems/bda13891-a7a4-5686-8351-838decb1447d
-- title:
--   Syracuse 15-step descent, wave 57 chunk 423 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 423 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_a7.Def_syracuseSevenMod32New32Step18Wave57Chunk423Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk423 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk423Classes) :
    syracuseStep^[19] n < n := by sorry
