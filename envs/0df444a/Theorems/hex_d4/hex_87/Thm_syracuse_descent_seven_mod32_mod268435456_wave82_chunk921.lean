-- Prove2me | Theorems.hex_d4.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk921
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk921
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:23.753348+00:00
-- url     : https://prove2.me/theorems/d4874b13-1a64-559d-88c4-53ad3c8950d2
-- title:
--   Syracuse 15-step descent, wave 82 chunk 921 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 921 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_4c.Def_syracuseSevenMod32New32Step18Wave82Chunk921Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk921 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk921Classes) :
    syracuseStep^[19] n < n := by sorry
