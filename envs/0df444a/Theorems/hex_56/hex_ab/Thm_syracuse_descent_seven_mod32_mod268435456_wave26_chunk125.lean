-- Prove2me | Theorems.hex_56.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk125
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk125
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:35.884148+00:00
-- url     : https://prove2.me/theorems/56abca4b-2c67-599c-8109-cbb7e3a3ee90
-- title:
--   Syracuse 15-step descent, wave 26 chunk 125 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 125 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_e5.Def_syracuseSevenMod32New30Step14Wave26Chunk125Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk125 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk125Classes) :
    syracuseStep^[15] n < n := by sorry
