-- Prove2me | Theorems.hex_52.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk41
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk41
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:53.903593+00:00
-- url     : https://prove2.me/theorems/5209a376-0cdc-564a-a0cd-6f26b5c3a448
-- title:
--   Syracuse 15-step descent, wave 22 chunk 41 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 41 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_46.Def_syracuseSevenMod32New30Step14Wave22Chunk41Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk41 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk41Classes) :
    syracuseStep^[15] n < n := by sorry
