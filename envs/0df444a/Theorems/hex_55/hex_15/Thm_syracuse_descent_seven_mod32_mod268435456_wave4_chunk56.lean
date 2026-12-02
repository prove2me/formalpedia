-- Prove2me | Theorems.hex_55.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk56
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk56
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:16.881612+00:00
-- url     : https://prove2.me/theorems/5515c2e9-5f77-510c-9610-aa9a0678473b
-- title:
--   Syracuse 15-step descent, wave 4 chunk 56 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 56 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_9f.Def_syracuseSevenMod32New28Step14Wave4Chunk56Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk56 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk56Classes) :
    syracuseStep^[15] n < n := by sorry
