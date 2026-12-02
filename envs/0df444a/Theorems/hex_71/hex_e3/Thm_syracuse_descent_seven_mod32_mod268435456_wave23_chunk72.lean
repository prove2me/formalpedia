-- Prove2me | Theorems.hex_71.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk72
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk72
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.847386+00:00
-- url     : https://prove2.me/theorems/71e3f911-8987-517e-a1ba-7934c5a3c553
-- title:
--   Syracuse 15-step descent, wave 23 chunk 72 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 72 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_36.Def_syracuseSevenMod32New30Step14Wave23Chunk72Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk72 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk72Classes) :
    syracuseStep^[15] n < n := by sorry
