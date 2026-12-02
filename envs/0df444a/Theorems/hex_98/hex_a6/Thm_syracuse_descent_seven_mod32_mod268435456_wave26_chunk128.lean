-- Prove2me | Theorems.hex_98.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk128
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk128
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.796375+00:00
-- url     : https://prove2.me/theorems/98a6e7d2-e0ed-56c1-8501-6408ffc6ddff
-- title:
--   Syracuse 15-step descent, wave 26 chunk 128 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 128 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_9f.Def_syracuseSevenMod32New30Step14Wave26Chunk128Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk128 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk128Classes) :
    syracuseStep^[15] n < n := by sorry
