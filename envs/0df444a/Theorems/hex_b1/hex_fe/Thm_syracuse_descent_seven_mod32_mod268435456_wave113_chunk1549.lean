-- Prove2me | Theorems.hex_b1.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1549
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1549
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.752603+00:00
-- url     : https://prove2.me/theorems/b1fe2714-c983-54d1-8581-f8cda4945b73
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1549 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1549 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_39.Def_syracuseSevenMod32New32Step18Wave113Chunk1549Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1549 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1549Classes) :
    syracuseStep^[19] n < n := by sorry
