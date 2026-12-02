-- Prove2me | Theorems.hex_94.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk44
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk44
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:24.65419+00:00
-- url     : https://prove2.me/theorems/947e0897-f71b-5434-858a-fcce64c779f0
-- title:
--   Syracuse 15-step descent, wave 38 chunk 44 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 44 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_50.Def_syracuseSevenMod32New32Step18Wave38Chunk44Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk44 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk44Classes) :
    syracuseStep^[19] n < n := by sorry
