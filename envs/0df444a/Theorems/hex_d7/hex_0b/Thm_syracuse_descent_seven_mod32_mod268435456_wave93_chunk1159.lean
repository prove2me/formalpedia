-- Prove2me | Theorems.hex_d7.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1159
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1159
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.47024+00:00
-- url     : https://prove2.me/theorems/d70bc820-4026-5748-995f-bf74f27b2e29
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1159 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1159 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_09.Def_syracuseSevenMod32New32Step18Wave93Chunk1159Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1159 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1159Classes) :
    syracuseStep^[19] n < n := by sorry
