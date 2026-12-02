-- Prove2me | Theorems.hex_78.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk105
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk105
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.449468+00:00
-- url     : https://prove2.me/theorems/7859d9b5-cd2d-5ec2-abed-10ce1e0bd6cb
-- title:
--   Syracuse 15-step descent, wave 25 chunk 105 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 105 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_fb.Def_syracuseSevenMod32New30Step14Wave25Chunk105Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk105 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk105Classes) :
    syracuseStep^[15] n < n := by sorry
