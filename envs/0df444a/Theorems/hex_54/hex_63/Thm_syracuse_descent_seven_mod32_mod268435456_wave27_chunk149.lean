-- Prove2me | Theorems.hex_54.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk149
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk149
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.478665+00:00
-- url     : https://prove2.me/theorems/5463b18b-6f19-5d75-a199-8a1a9d91bfda
-- title:
--   Syracuse 15-step descent, wave 27 chunk 149 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 149 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_a2.Def_syracuseSevenMod32New30Step14Wave27Chunk149Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk149 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk149Classes) :
    syracuseStep^[15] n < n := by sorry
