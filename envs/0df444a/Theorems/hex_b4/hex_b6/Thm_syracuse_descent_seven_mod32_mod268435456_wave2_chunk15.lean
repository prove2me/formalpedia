-- Prove2me | Theorems.hex_b4.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk15
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk15
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:08.294858+00:00
-- url     : https://prove2.me/theorems/b4b629ad-0236-53b1-bb3d-ba7e5a3b11c2
-- title:
--   Syracuse 15-step descent, wave 2 chunk 15 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 15 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_09.hex_2b.Def_syracuseSevenMod32New28Step14Wave2Chunk15Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk15 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk15Classes) :
    syracuseStep^[15] n < n := by sorry
