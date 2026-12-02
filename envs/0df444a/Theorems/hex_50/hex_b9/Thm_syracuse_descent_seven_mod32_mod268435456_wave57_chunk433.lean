-- Prove2me | Theorems.hex_50.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk433
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk433
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.829206+00:00
-- url     : https://prove2.me/theorems/50b90b5e-ad25-579f-b9fb-7cda01e04d5c
-- title:
--   Syracuse 15-step descent, wave 57 chunk 433 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 433 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_74.Def_syracuseSevenMod32New32Step18Wave57Chunk433Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk433 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk433Classes) :
    syracuseStep^[19] n < n := by sorry
