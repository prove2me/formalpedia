-- Prove2me | Theorems.hex_4f.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk73
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk73
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.731887+00:00
-- url     : https://prove2.me/theorems/4f5b072e-7350-57e9-895a-cc5ce7e6de9e
-- title:
--   Syracuse 15-step descent, wave 23 chunk 73 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 73 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_7d.Def_syracuseSevenMod32New30Step14Wave23Chunk73Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk73 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk73Classes) :
    syracuseStep^[15] n < n := by sorry
