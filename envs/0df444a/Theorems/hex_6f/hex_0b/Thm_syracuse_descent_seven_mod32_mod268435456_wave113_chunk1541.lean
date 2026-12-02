-- Prove2me | Theorems.hex_6f.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1541
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1541
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.472394+00:00
-- url     : https://prove2.me/theorems/6f0b8a60-0a6e-500f-b22d-2ea058995238
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1541 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1541 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_09.hex_50.Def_syracuseSevenMod32New32Step18Wave113Chunk1541Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1541 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1541Classes) :
    syracuseStep^[19] n < n := by sorry
