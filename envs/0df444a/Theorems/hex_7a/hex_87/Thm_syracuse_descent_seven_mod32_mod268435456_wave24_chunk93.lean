-- Prove2me | Theorems.hex_7a.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk93
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk93
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.230806+00:00
-- url     : https://prove2.me/theorems/7a8717c3-6738-5dcc-92f2-e39abd2da331
-- title:
--   Syracuse 15-step descent, wave 24 chunk 93 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 93 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_36.Def_syracuseSevenMod32New30Step14Wave24Chunk93Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk93 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk93Classes) :
    syracuseStep^[15] n < n := by sorry
