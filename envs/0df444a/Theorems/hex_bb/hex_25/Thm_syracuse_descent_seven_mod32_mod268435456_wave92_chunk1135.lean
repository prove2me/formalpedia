-- Prove2me | Theorems.hex_bb.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1135
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1135
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.560998+00:00
-- url     : https://prove2.me/theorems/bb25f18e-87f5-5dd3-9b48-b16624072565
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1135 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1135 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_f4.Def_syracuseSevenMod32New32Step18Wave92Chunk1135Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1135 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1135Classes) :
    syracuseStep^[19] n < n := by sorry
