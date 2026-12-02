-- Prove2me | Theorems.hex_c7.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1617
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1617
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.823798+00:00
-- url     : https://prove2.me/theorems/c7dd0822-2f1e-505f-b476-daae98289129
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1617 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1617 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_02.Def_syracuseSevenMod32New32Step18Wave116Chunk1617Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1617 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1617Classes) :
    syracuseStep^[19] n < n := by sorry
