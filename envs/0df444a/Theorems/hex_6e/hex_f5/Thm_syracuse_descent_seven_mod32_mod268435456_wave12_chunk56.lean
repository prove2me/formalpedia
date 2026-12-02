-- Prove2me | Theorems.hex_6e.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk56
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk56
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.217122+00:00
-- url     : https://prove2.me/theorems/6ef523eb-6fd7-5643-a1cf-381ebbcad036
-- title:
--   Syracuse 15-step descent, wave 12 chunk 56 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 56 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_4e.Def_syracuseSevenMod32New28Step16Wave12Chunk56Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk56 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk56Classes) :
    syracuseStep^[17] n < n := by sorry
