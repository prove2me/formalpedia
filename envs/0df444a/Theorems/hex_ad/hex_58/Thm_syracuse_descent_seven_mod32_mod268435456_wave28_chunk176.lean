-- Prove2me | Theorems.hex_ad.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk176
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk176
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.095154+00:00
-- url     : https://prove2.me/theorems/ad5895d1-c5ed-5af9-b5ac-f315fe193e85
-- title:
--   Syracuse 15-step descent, wave 28 chunk 176 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 176 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_b0.Def_syracuseSevenMod32New30Step14Wave28Chunk176Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk176 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk176Classes) :
    syracuseStep^[15] n < n := by sorry
