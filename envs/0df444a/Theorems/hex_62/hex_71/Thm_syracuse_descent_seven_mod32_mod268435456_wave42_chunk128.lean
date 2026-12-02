-- Prove2me | Theorems.hex_62.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk128
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk128
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.078028+00:00
-- url     : https://prove2.me/theorems/6271a83a-d2cf-5cf1-b4f8-a24da7a9bd08
-- title:
--   Syracuse 15-step descent, wave 42 chunk 128 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 128 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f7.hex_fa.Def_syracuseSevenMod32New32Step18Wave42Chunk128Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk128 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk128Classes) :
    syracuseStep^[19] n < n := by sorry
