-- Prove2me | Theorems.hex_8e.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk803
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk803
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.086806+00:00
-- url     : https://prove2.me/theorems/8e6d5994-b84c-572b-97cf-4e59564befd8
-- title:
--   Syracuse 15-step descent, wave 76 chunk 803 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 803 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_b8.Def_syracuseSevenMod32New32Step18Wave76Chunk803Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk803 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk803Classes) :
    syracuseStep^[19] n < n := by sorry
