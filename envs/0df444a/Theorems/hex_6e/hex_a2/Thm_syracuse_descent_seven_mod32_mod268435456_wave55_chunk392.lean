-- Prove2me | Theorems.hex_6e.hex_a2.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk392
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk392
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.89534+00:00
-- url     : https://prove2.me/theorems/6ea236c9-37a3-5acd-b590-a11a45d71785
-- title:
--   Syracuse 15-step descent, wave 55 chunk 392 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 392 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_50.Def_syracuseSevenMod32New32Step18Wave55Chunk392Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk392 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk392Classes) :
    syracuseStep^[19] n < n := by sorry
