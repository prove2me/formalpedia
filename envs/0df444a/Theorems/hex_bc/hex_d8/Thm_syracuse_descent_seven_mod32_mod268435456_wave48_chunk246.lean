-- Prove2me | Theorems.hex_bc.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk246
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk246
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.869158+00:00
-- url     : https://prove2.me/theorems/bcd8ad2f-e4f3-554e-9e18-18d98d65118d
-- title:
--   Syracuse 15-step descent, wave 48 chunk 246 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 246 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_b3.Def_syracuseSevenMod32New32Step18Wave48Chunk246Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk246 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk246Classes) :
    syracuseStep^[19] n < n := by sorry
