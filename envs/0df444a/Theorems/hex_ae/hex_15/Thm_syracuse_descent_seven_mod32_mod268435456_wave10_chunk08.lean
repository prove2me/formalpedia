-- Prove2me | Theorems.hex_ae.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk08
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk08
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.569126+00:00
-- url     : https://prove2.me/theorems/ae1563dd-56ca-5b1d-a312-fb5c5f3f3267
-- title:
--   Syracuse 15-step descent, wave 10 chunk 8 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 8 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_6f.Def_syracuseSevenMod32New28Step16Wave10Chunk08Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk08 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk08Classes) :
    syracuseStep^[17] n < n := by sorry
