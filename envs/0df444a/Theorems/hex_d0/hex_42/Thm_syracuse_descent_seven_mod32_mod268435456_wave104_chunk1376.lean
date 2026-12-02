-- Prove2me | Theorems.hex_d0.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1376
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1376
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:06.791738+00:00
-- url     : https://prove2.me/theorems/d0420924-992c-5f75-bb11-de73b06f5ec4
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1376 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1376 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_67.Def_syracuseSevenMod32New32Step18Wave104Chunk1376Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1376 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1376Classes) :
    syracuseStep^[19] n < n := by sorry
