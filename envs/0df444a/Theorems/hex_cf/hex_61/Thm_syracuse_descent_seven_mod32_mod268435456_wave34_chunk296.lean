-- Prove2me | Theorems.hex_cf.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk296
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk296
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:03.06567+00:00
-- url     : https://prove2.me/theorems/cf618db3-6838-5d45-87bf-41995c99fbd6
-- title:
--   Syracuse 15-step descent, wave 34 chunk 296 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 296 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_4f.Def_syracuseSevenMod32New30Step14Wave34Chunk296Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk296 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk296Classes) :
    syracuseStep^[15] n < n := by sorry
