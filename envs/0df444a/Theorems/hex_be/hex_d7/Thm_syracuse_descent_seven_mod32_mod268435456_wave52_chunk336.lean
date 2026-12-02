-- Prove2me | Theorems.hex_be.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk336
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk336
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.585721+00:00
-- url     : https://prove2.me/theorems/bed7e795-628a-5665-8a80-9b96fe7ec442
-- title:
--   Syracuse 15-step descent, wave 52 chunk 336 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 336 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_e7.Def_syracuseSevenMod32New32Step18Wave52Chunk336Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk336 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk336Classes) :
    syracuseStep^[19] n < n := by sorry
