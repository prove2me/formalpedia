-- Prove2me | Theorems.hex_74.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk47
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk47
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:54.710973+00:00
-- url     : https://prove2.me/theorems/74f5325b-bb20-579e-847c-7f6f5f328d3f
-- title:
--   Syracuse 15-step descent, wave 22 chunk 47 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 47 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_ed.Def_syracuseSevenMod32New30Step14Wave22Chunk47Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk47 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk47Classes) :
    syracuseStep^[15] n < n := by sorry
