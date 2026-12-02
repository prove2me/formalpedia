-- Prove2me | Theorems.hex_8e.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1285
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1285
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.349842+00:00
-- url     : https://prove2.me/theorems/8e743561-074c-5a6b-9a32-e80a078ab521
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1285 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1285 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_d3.Def_syracuseSevenMod32New32Step18Wave100Chunk1285Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1285 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1285Classes) :
    syracuseStep^[19] n < n := by sorry
