-- Prove2me | Theorems.hex_8b.hex_19.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk152
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk152
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.724443+00:00
-- url     : https://prove2.me/theorems/8b19c6fb-d339-5b60-8fd2-c52d4536739a
-- title:
--   Syracuse 15-step descent, wave 27 chunk 152 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 152 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_0f.Def_syracuseSevenMod32New30Step14Wave27Chunk152Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk152 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk152Classes) :
    syracuseStep^[15] n < n := by sorry
