-- Prove2me | Theorems.hex_b2.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk172
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk172
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.323994+00:00
-- url     : https://prove2.me/theorems/b2df03c3-0623-5186-b3e7-bdb4dbd54272
-- title:
--   Syracuse 15-step descent, wave 28 chunk 172 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 172 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_fc.Def_syracuseSevenMod32New30Step14Wave28Chunk172Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk172 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk172Classes) :
    syracuseStep^[15] n < n := by sorry
