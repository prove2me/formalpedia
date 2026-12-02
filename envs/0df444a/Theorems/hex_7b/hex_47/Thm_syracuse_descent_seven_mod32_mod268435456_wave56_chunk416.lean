-- Prove2me | Theorems.hex_7b.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk416
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk416
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:41.118578+00:00
-- url     : https://prove2.me/theorems/7b47b191-b3b8-5c40-9716-f79445a53542
-- title:
--   Syracuse 15-step descent, wave 56 chunk 416 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 416 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_16.Def_syracuseSevenMod32New32Step18Wave56Chunk416Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk416 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk416Classes) :
    syracuseStep^[19] n < n := by sorry
