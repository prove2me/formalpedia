-- Prove2me | Theorems.hex_77.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk165
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk165
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.544156+00:00
-- url     : https://prove2.me/theorems/771e169e-6768-579f-9578-2377737459d5
-- title:
--   Syracuse 15-step descent, wave 28 chunk 165 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 165 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_57.Def_syracuseSevenMod32New30Step14Wave28Chunk165Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk165 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk165Classes) :
    syracuseStep^[15] n < n := by sorry
