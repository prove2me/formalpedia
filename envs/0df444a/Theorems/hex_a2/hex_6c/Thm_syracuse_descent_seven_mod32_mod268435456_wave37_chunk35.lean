-- Prove2me | Theorems.hex_a2.hex_6c.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk35
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk35
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.892472+00:00
-- url     : https://prove2.me/theorems/a26c315d-e791-5fc3-b8a8-0c3f15e07555
-- title:
--   Syracuse 15-step descent, wave 37 chunk 35 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 35 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_5e.Def_syracuseSevenMod32New32Step18Wave37Chunk35Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk35 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk35Classes) :
    syracuseStep^[19] n < n := by sorry
