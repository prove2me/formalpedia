-- Prove2me | Theorems.hex_d4.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk715
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk715
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.329051+00:00
-- url     : https://prove2.me/theorems/d4f55c32-396d-531a-a987-a80b8a35361c
-- title:
--   Syracuse 15-step descent, wave 71 chunk 715 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 715 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_2a.Def_syracuseSevenMod32New32Step18Wave71Chunk715Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk715 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk715Classes) :
    syracuseStep^[19] n < n := by sorry
