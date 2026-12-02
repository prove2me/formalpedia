-- Prove2me | Theorems.hex_83.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk154
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk154
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.303157+00:00
-- url     : https://prove2.me/theorems/8341c666-9b7e-5590-9887-4a95449abbf2
-- title:
--   Syracuse 15-step descent, wave 27 chunk 154 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 154 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_05.Def_syracuseSevenMod32New30Step14Wave27Chunk154Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk154 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk154Classes) :
    syracuseStep^[15] n < n := by sorry
