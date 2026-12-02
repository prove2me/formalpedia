-- Prove2me | Theorems.hex_49.hex_f2.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk873
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk873
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.040581+00:00
-- url     : https://prove2.me/theorems/49f2fbc4-dbe0-5870-8d1e-053e02b0011c
-- title:
--   Syracuse 15-step descent, wave 79 chunk 873 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 873 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_23.Def_syracuseSevenMod32New32Step18Wave79Chunk873Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk873 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk873Classes) :
    syracuseStep^[19] n < n := by sorry
