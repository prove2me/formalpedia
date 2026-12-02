-- Prove2me | Theorems.hex_b9.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk10
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk10
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.505692+00:00
-- url     : https://prove2.me/theorems/b9c77be0-ed4e-5188-bf6f-48c0c6cdee9b
-- title:
--   Syracuse 15-step descent, wave 20 chunk 10 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 10 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_21.Def_syracuseSevenMod32New30Step14Wave20Chunk10Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk10 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk10Classes) :
    syracuseStep^[15] n < n := by sorry
