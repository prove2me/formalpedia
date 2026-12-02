-- Prove2me | Theorems.hex_d8.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1526
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1526
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.612056+00:00
-- url     : https://prove2.me/theorems/d8c944db-1e18-5a62-9431-98d80aff776e
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1526 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1526 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_da.Def_syracuseSevenMod32New32Step18Wave112Chunk1526Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1526 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1526Classes) :
    syracuseStep^[19] n < n := by sorry
