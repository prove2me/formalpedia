-- Prove2me | Theorems.hex_50.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk90
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk90
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.110162+00:00
-- url     : https://prove2.me/theorems/5097080e-e97a-58b3-b8f7-fbf3fbd80b82
-- title:
--   Syracuse 15-step descent, wave 24 chunk 90 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 90 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_49.Def_syracuseSevenMod32New30Step14Wave24Chunk90Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk90 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk90Classes) :
    syracuseStep^[15] n < n := by sorry
