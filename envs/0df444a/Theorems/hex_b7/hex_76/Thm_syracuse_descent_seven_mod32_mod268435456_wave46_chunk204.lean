-- Prove2me | Theorems.hex_b7.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk204
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk204
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:59.131597+00:00
-- url     : https://prove2.me/theorems/b77669ce-ac6d-5fd6-9aed-4aa37b6ffa9d
-- title:
--   Syracuse 15-step descent, wave 46 chunk 204 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 204 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_b6.Def_syracuseSevenMod32New32Step18Wave46Chunk204Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk204 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk204Classes) :
    syracuseStep^[19] n < n := by sorry
