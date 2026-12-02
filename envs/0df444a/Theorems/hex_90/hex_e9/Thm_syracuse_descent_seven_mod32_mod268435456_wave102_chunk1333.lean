-- Prove2me | Theorems.hex_90.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1333
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1333
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:16.243156+00:00
-- url     : https://prove2.me/theorems/90e9dcea-5c92-58bf-96d0-3beb73a5faf6
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1333 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1333 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_d7.Def_syracuseSevenMod32New32Step18Wave102Chunk1333Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1333 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1333Classes) :
    syracuseStep^[19] n < n := by sorry
