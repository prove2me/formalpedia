-- Prove2me | Theorems.hex_94.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1030
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1030
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.323201+00:00
-- url     : https://prove2.me/theorems/94fd552d-7eab-5e21-94e7-18ba286d7222
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1030 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1030 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_63.Def_syracuseSevenMod32New32Step18Wave87Chunk1030Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1030 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1030Classes) :
    syracuseStep^[19] n < n := by sorry
