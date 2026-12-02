-- Prove2me | Theorems.hex_b7.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk52
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk52
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.411649+00:00
-- url     : https://prove2.me/theorems/b74a719a-aab7-5fb5-80a4-93fd47b5ac92
-- title:
--   Syracuse 15-step descent, wave 22 chunk 52 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 52 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_29.Def_syracuseSevenMod32New30Step14Wave22Chunk52Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk52 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk52Classes) :
    syracuseStep^[15] n < n := by sorry
