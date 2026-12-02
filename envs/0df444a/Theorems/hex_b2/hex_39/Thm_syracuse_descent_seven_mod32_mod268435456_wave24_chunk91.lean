-- Prove2me | Theorems.hex_b2.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk91
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk91
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.270144+00:00
-- url     : https://prove2.me/theorems/b2397ca8-f8fe-570d-9cbd-b94d7acf6b85
-- title:
--   Syracuse 15-step descent, wave 24 chunk 91 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 91 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_8e.Def_syracuseSevenMod32New30Step14Wave24Chunk91Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk91 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk91Classes) :
    syracuseStep^[15] n < n := by sorry
