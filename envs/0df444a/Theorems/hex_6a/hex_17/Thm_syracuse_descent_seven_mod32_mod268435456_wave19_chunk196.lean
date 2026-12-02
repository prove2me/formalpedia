-- Prove2me | Theorems.hex_6a.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk196
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk196
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.981169+00:00
-- url     : https://prove2.me/theorems/6a1749ef-8ba1-5c3c-9944-c4d9fec6041b
-- title:
--   Syracuse 15-step descent, wave 19 chunk 196 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 196 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_27.Def_syracuseSevenMod32New28Step16Wave19Chunk196Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk196 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk196Classes) :
    syracuseStep^[17] n < n := by sorry
