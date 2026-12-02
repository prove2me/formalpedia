-- Prove2me | Theorems.hex_9f.hex_d1.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk138
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk138
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.409652+00:00
-- url     : https://prove2.me/theorems/9fd1d8e2-2012-572b-8cd0-4c42b0930f2b
-- title:
--   Syracuse 15-step descent, wave 26 chunk 138 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 138 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_3d.Def_syracuseSevenMod32New30Step14Wave26Chunk138Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk138 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk138Classes) :
    syracuseStep^[15] n < n := by sorry
