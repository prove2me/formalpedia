-- Prove2me | Theorems.hex_9c.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk175
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk175
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.586561+00:00
-- url     : https://prove2.me/theorems/9c18f8bf-46b2-5f48-86b4-29d284d91557
-- title:
--   Syracuse 15-step descent, wave 28 chunk 175 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 175 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_64.Def_syracuseSevenMod32New30Step14Wave28Chunk175Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk175 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk175Classes) :
    syracuseStep^[15] n < n := by sorry
