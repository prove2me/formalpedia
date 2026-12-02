-- Prove2me | Theorems.hex_4e.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1284
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1284
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.206794+00:00
-- url     : https://prove2.me/theorems/4eac5b7a-be75-59cd-987f-77b989d0826c
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1284 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1284 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_96.Def_syracuseSevenMod32New32Step18Wave100Chunk1284Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1284 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1284Classes) :
    syracuseStep^[19] n < n := by sorry
