-- Prove2me | Theorems.hex_b0.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk220
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk220
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:24.587575+00:00
-- url     : https://prove2.me/theorems/b07a7fae-e891-5591-bc80-189c299e2252
-- title:
--   Syracuse 15-step descent, wave 30 chunk 220 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 220 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_cd.Def_syracuseSevenMod32New30Step14Wave30Chunk220Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk220 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk220Classes) :
    syracuseStep^[15] n < n := by sorry
