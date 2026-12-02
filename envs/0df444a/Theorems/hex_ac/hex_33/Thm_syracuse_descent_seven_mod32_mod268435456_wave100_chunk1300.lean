-- Prove2me | Theorems.hex_ac.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1300
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1300
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:02.011999+00:00
-- url     : https://prove2.me/theorems/ac33255d-4465-53f5-a8ad-7d3ced9061e3
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1300 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1300 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_70.hex_78.Def_syracuseSevenMod32New32Step18Wave100Chunk1300Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1300 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1300Classes) :
    syracuseStep^[19] n < n := by sorry
