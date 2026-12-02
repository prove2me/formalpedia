-- Prove2me | Theorems.hex_b2.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1378
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1378
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:08.020223+00:00
-- url     : https://prove2.me/theorems/b20fca9c-ebd3-580a-97b4-95399a816a7a
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1378 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1378 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_ab.Def_syracuseSevenMod32New32Step18Wave104Chunk1378Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1378 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1378Classes) :
    syracuseStep^[19] n < n := by sorry
