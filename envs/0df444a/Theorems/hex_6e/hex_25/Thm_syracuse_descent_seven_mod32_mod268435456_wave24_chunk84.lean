-- Prove2me | Theorems.hex_6e.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk84
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk84
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.552344+00:00
-- url     : https://prove2.me/theorems/6e25b37c-978a-59b2-a000-4d1047abed1d
-- title:
--   Syracuse 15-step descent, wave 24 chunk 84 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 84 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_85.hex_a9.Def_syracuseSevenMod32New30Step14Wave24Chunk84Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk84 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk84Classes) :
    syracuseStep^[15] n < n := by sorry
