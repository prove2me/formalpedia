-- Prove2me | Theorems.hex_6e.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk86
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk86
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.269959+00:00
-- url     : https://prove2.me/theorems/6e83d750-03f9-5df7-8007-d229ff204c4b
-- title:
--   Syracuse 15-step descent, wave 24 chunk 86 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 86 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e4.hex_f4.Def_syracuseSevenMod32New30Step14Wave24Chunk86Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk86 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk86Classes) :
    syracuseStep^[15] n < n := by sorry
