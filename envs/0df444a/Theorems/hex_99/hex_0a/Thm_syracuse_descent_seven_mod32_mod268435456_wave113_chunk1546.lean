-- Prove2me | Theorems.hex_99.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1546
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1546
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.319168+00:00
-- url     : https://prove2.me/theorems/990a34b9-31c6-5c55-8a5f-08e276743b17
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1546 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1546 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_6d.Def_syracuseSevenMod32New32Step18Wave113Chunk1546Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1546 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1546Classes) :
    syracuseStep^[19] n < n := by sorry
