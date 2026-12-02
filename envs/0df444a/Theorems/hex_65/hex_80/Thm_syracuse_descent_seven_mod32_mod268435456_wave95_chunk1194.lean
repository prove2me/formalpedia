-- Prove2me | Theorems.hex_65.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1194
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1194
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:14.098983+00:00
-- url     : https://prove2.me/theorems/6580937a-5db7-57db-a327-9f51ddb55564
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1194 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1194 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_e9.Def_syracuseSevenMod32New32Step18Wave95Chunk1194Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1194 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1194Classes) :
    syracuseStep^[19] n < n := by sorry
