-- Prove2me | Theorems.hex_5c.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk92
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk92
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.276329+00:00
-- url     : https://prove2.me/theorems/5c847c2f-2cf3-57f4-9164-d84bfc9dec8f
-- title:
--   Syracuse 15-step descent, wave 24 chunk 92 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 92 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_42.hex_f4.Def_syracuseSevenMod32New30Step14Wave24Chunk92Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk92 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk92Classes) :
    syracuseStep^[15] n < n := by sorry
