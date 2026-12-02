-- Prove2me | Theorems.hex_75.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk142
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk142
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.049381+00:00
-- url     : https://prove2.me/theorems/758cf39a-957e-56d0-8d5b-b867f9a55877
-- title:
--   Syracuse 15-step descent, wave 17 chunk 142 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 142 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_34.Def_syracuseSevenMod32New28Step16Wave17Chunk142Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk142 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk142Classes) :
    syracuseStep^[17] n < n := by sorry
