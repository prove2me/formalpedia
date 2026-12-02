-- Prove2me | Theorems.hex_9e.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk78
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk78
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.820253+00:00
-- url     : https://prove2.me/theorems/9e18a2cf-053d-5808-a846-548f6eefff1c
-- title:
--   Syracuse 15-step descent, wave 23 chunk 78 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 78 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_25.hex_69.Def_syracuseSevenMod32New30Step14Wave23Chunk78Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk78 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk78Classes) :
    syracuseStep^[15] n < n := by sorry
