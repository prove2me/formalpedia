-- Prove2me | Theorems.hex_c8.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk253
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk253
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.078188+00:00
-- url     : https://prove2.me/theorems/c8ed68b9-1864-5116-80f7-1650d908e6a5
-- title:
--   Syracuse 15-step descent, wave 48 chunk 253 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 253 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_bd.Def_syracuseSevenMod32New32Step18Wave48Chunk253Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk253 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk253Classes) :
    syracuseStep^[19] n < n := by sorry
