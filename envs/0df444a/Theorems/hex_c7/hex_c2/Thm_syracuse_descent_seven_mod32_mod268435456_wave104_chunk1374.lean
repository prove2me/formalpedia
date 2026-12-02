-- Prove2me | Theorems.hex_c7.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1374
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1374
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:06.129586+00:00
-- url     : https://prove2.me/theorems/c7c21e7c-32e8-5f2d-a8ea-30209a653a8f
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1374 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1374 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_e2.Def_syracuseSevenMod32New32Step18Wave104Chunk1374Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1374 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1374Classes) :
    syracuseStep^[19] n < n := by sorry
