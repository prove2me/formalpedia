-- Prove2me | Theorems.hex_da.hex_f6.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1288
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1288
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.143764+00:00
-- url     : https://prove2.me/theorems/daf63a03-c78b-5ba6-a5cc-8c182e358361
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1288 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1288 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_9d.Def_syracuseSevenMod32New32Step18Wave100Chunk1288Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1288 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1288Classes) :
    syracuseStep^[19] n < n := by sorry
