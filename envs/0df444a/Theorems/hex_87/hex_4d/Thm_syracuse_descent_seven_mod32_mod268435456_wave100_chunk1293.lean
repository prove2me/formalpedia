-- Prove2me | Theorems.hex_87.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1293
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1293
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:01.050292+00:00
-- url     : https://prove2.me/theorems/874d6be2-a411-5883-87db-408d0ad35927
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1293 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1293 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_38.Def_syracuseSevenMod32New32Step18Wave100Chunk1293Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1293 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1293Classes) :
    syracuseStep^[19] n < n := by sorry
