-- Prove2me | Theorems.hex_89.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk271
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk271
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:52.256442+00:00
-- url     : https://prove2.me/theorems/89dacdb9-7bf3-5035-ad96-d0ebe0121454
-- title:
--   Syracuse 15-step descent, wave 33 chunk 271 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 271 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_0d.Def_syracuseSevenMod32New30Step14Wave33Chunk271Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk271 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk271Classes) :
    syracuseStep^[15] n < n := by sorry
