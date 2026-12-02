-- Prove2me | Theorems.hex_cd.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1472
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1472
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.482434+00:00
-- url     : https://prove2.me/theorems/cd10710e-f1b8-5129-8249-8eb30db3af9e
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1472 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1472 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_b1.Def_syracuseSevenMod32New32Step18Wave109Chunk1472Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1472 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1472Classes) :
    syracuseStep^[19] n < n := by sorry
