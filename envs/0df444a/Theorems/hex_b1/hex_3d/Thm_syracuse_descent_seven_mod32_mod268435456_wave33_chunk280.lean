-- Prove2me | Theorems.hex_b1.hex_3d.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk280
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk280
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:54.361224+00:00
-- url     : https://prove2.me/theorems/b13d20d1-60b1-5a7a-9e18-dbffb389a0b3
-- title:
--   Syracuse 15-step descent, wave 33 chunk 280 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 280 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_79.hex_64.Def_syracuseSevenMod32New30Step14Wave33Chunk280Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk280 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk280Classes) :
    syracuseStep^[15] n < n := by sorry
