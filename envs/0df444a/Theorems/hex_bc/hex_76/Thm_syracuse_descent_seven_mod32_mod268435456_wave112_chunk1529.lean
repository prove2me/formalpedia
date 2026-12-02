-- Prove2me | Theorems.hex_bc.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1529
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1529
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.87275+00:00
-- url     : https://prove2.me/theorems/bc76b134-9c7e-5c0e-acf7-a6e1335ac6d3
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1529 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1529 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_a4.Def_syracuseSevenMod32New32Step18Wave112Chunk1529Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1529 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1529Classes) :
    syracuseStep^[19] n < n := by sorry
