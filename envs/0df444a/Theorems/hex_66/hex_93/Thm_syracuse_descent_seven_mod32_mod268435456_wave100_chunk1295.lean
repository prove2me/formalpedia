-- Prove2me | Theorems.hex_66.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1295
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1295
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.852462+00:00
-- url     : https://prove2.me/theorems/6693d0c4-7bd8-5207-a7b2-af91881a0ae5
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1295 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1295 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_7b.Def_syracuseSevenMod32New32Step18Wave100Chunk1295Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1295 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1295Classes) :
    syracuseStep^[19] n < n := by sorry
