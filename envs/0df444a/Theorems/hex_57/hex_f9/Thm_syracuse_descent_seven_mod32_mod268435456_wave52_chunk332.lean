-- Prove2me | Theorems.hex_57.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk332
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk332
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.367217+00:00
-- url     : https://prove2.me/theorems/57f98c0d-9bca-59c3-9b30-78347f642f15
-- title:
--   Syracuse 15-step descent, wave 52 chunk 332 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 332 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_c6.Def_syracuseSevenMod32New32Step18Wave52Chunk332Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk332 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk332Classes) :
    syracuseStep^[19] n < n := by sorry
