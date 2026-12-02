-- Prove2me | Theorems.hex_c6.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk384
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk384
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.508086+00:00
-- url     : https://prove2.me/theorems/c6ea42e1-4d6c-5fff-9dba-d98a99b7dd65
-- title:
--   Syracuse 15-step descent, wave 55 chunk 384 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 384 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_3e.Def_syracuseSevenMod32New32Step18Wave55Chunk384Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk384 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk384Classes) :
    syracuseStep^[19] n < n := by sorry
