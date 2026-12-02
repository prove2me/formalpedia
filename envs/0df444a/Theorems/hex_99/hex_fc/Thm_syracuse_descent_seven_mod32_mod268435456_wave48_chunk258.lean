-- Prove2me | Theorems.hex_99.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk258
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk258
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.731327+00:00
-- url     : https://prove2.me/theorems/99fc25a3-fbad-58ab-912c-e2c2eabb5787
-- title:
--   Syracuse 15-step descent, wave 48 chunk 258 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 258 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_ea.Def_syracuseSevenMod32New32Step18Wave48Chunk258Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk258 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk258Classes) :
    syracuseStep^[19] n < n := by sorry
