-- Prove2me | Theorems.hex_d0.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk33
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk33
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.903368+00:00
-- url     : https://prove2.me/theorems/d02ec0be-896c-5be6-9eb3-37b18d56fb60
-- title:
--   Syracuse 15-step descent, wave 11 chunk 33 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 33 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_2f.Def_syracuseSevenMod32New28Step16Wave11Chunk33Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk33 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk33Classes) :
    syracuseStep^[17] n < n := by sorry
