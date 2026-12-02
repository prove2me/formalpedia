-- Prove2me | Theorems.hex_97.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk59
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk59
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:56.272755+00:00
-- url     : https://prove2.me/theorems/97c7d5a4-1050-5491-b6a5-33a24e74e636
-- title:
--   Syracuse 15-step descent, wave 22 chunk 59 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 59 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_65.Def_syracuseSevenMod32New30Step14Wave22Chunk59Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk59 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk59Classes) :
    syracuseStep^[15] n < n := by sorry
