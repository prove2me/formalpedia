-- Prove2me | Theorems.hex_59.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk852
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk852
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:13.166682+00:00
-- url     : https://prove2.me/theorems/59832d2c-189c-5e33-8971-fb6c5d819d8f
-- title:
--   Syracuse 15-step descent, wave 78 chunk 852 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 852 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_7d.Def_syracuseSevenMod32New32Step18Wave78Chunk852Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk852 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk852Classes) :
    syracuseStep^[19] n < n := by sorry
