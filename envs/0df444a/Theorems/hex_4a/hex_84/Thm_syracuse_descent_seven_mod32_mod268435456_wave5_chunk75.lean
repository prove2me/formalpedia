-- Prove2me | Theorems.hex_4a.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk75
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk75
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.7921+00:00
-- url     : https://prove2.me/theorems/4a84ebd2-b7ea-5009-b39e-bf138d43e845
-- title:
--   Syracuse 15-step descent, wave 5 chunk 75 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 75 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_e0.Def_syracuseSevenMod32New28Step14Wave5Chunk75Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk75 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk75Classes) :
    syracuseStep^[15] n < n := by sorry
