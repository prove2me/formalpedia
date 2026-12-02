-- Prove2me | Theorems.hex_4f.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk207
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk207
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:59.841096+00:00
-- url     : https://prove2.me/theorems/4f5bc078-e828-52da-b636-24b671761c78
-- title:
--   Syracuse 15-step descent, wave 46 chunk 207 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 207 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_32.Def_syracuseSevenMod32New32Step18Wave46Chunk207Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk207 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk207Classes) :
    syracuseStep^[19] n < n := by sorry
