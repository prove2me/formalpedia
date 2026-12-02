-- Prove2me | Theorems.hex_5a.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk316
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk316
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.966707+00:00
-- url     : https://prove2.me/theorems/5a284619-3f29-59d8-af82-29674fef4fdc
-- title:
--   Syracuse 15-step descent, wave 35 chunk 316 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 316 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_62.Def_syracuseSevenMod32New30Step14Wave35Chunk316Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk316 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk316Classes) :
    syracuseStep^[15] n < n := by sorry
