-- Prove2me | Theorems.hex_c2.hex_57.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1349
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1349
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.962306+00:00
-- url     : https://prove2.me/theorems/c257a6a0-a18a-5464-950b-f2f8dbed1cf5
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1349 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1349 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_d2.Def_syracuseSevenMod32New32Step18Wave103Chunk1349Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1349 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1349Classes) :
    syracuseStep^[19] n < n := by sorry
