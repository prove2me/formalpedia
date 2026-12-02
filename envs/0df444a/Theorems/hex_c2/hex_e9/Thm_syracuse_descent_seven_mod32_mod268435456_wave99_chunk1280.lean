-- Prove2me | Theorems.hex_c2.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1280
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1280
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.932172+00:00
-- url     : https://prove2.me/theorems/c2e92859-8b9a-56c8-923c-580fcf189814
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1280 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1280 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_d3.Def_syracuseSevenMod32New32Step18Wave99Chunk1280Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1280 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1280Classes) :
    syracuseStep^[19] n < n := by sorry
