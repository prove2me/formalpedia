-- Prove2me | Theorems.hex_a6.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk123
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk123
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:35.633033+00:00
-- url     : https://prove2.me/theorems/a64b4cdb-753f-5c2b-bb7c-145851496644
-- title:
--   Syracuse 15-step descent, wave 26 chunk 123 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 123 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_a5.Def_syracuseSevenMod32New30Step14Wave26Chunk123Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk123 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk123Classes) :
    syracuseStep^[15] n < n := by sorry
