-- Prove2me | Theorems.hex_93.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk169
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk169
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.856485+00:00
-- url     : https://prove2.me/theorems/93e640e2-ceb0-58b3-9c1b-dc10c393a944
-- title:
--   Syracuse 15-step descent, wave 18 chunk 169 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 169 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_e6.Def_syracuseSevenMod32New28Step16Wave18Chunk169Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk169 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk169Classes) :
    syracuseStep^[17] n < n := by sorry
