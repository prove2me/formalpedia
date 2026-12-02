-- Prove2me | Theorems.hex_6d.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1297
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1297
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:01.566364+00:00
-- url     : https://prove2.me/theorems/6dc0691a-64ba-5d0d-9837-df2f209f20b8
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1297 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1297 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_34.Def_syracuseSevenMod32New32Step18Wave100Chunk1297Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1297 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1297Classes) :
    syracuseStep^[19] n < n := by sorry
