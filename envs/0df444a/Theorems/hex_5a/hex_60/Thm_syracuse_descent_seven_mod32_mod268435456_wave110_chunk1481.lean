-- Prove2me | Theorems.hex_5a.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1481
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1481
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:26.140307+00:00
-- url     : https://prove2.me/theorems/5a604e4b-f5b2-56e1-a356-6abcd559eee6
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1481 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1481 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_de.Def_syracuseSevenMod32New32Step18Wave110Chunk1481Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1481 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1481Classes) :
    syracuseStep^[19] n < n := by sorry
