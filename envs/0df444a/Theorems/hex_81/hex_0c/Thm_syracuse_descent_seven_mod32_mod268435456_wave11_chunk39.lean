-- Prove2me | Theorems.hex_81.hex_0c.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk39
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk39
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:17.411077+00:00
-- url     : https://prove2.me/theorems/810cfa5c-4936-5a60-a35f-122daefe3429
-- title:
--   Syracuse 15-step descent, wave 11 chunk 39 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 39 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_3f.Def_syracuseSevenMod32New28Step16Wave11Chunk39Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk39 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk39Classes) :
    syracuseStep^[17] n < n := by sorry
