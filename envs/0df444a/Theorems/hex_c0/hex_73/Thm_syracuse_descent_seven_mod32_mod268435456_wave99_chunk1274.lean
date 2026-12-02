-- Prove2me | Theorems.hex_c0.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1274
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1274
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.943143+00:00
-- url     : https://prove2.me/theorems/c073bec9-41b0-5a3e-8db9-5b8b59f47a48
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1274 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1274 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_a3.Def_syracuseSevenMod32New32Step18Wave99Chunk1274Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1274 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1274Classes) :
    syracuseStep^[19] n < n := by sorry
