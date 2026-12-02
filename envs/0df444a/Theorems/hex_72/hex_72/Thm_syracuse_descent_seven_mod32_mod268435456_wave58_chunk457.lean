-- Prove2me | Theorems.hex_72.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk457
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk457
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.239347+00:00
-- url     : https://prove2.me/theorems/7272f18e-0baa-59d3-90b6-c15c392d16d9
-- title:
--   Syracuse 15-step descent, wave 58 chunk 457 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 457 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_35.Def_syracuseSevenMod32New32Step18Wave58Chunk457Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk457 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk457Classes) :
    syracuseStep^[19] n < n := by sorry
