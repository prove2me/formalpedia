-- Prove2me | Theorems.hex_d8.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk195
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk195
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:17:00.142158+00:00
-- url     : https://prove2.me/theorems/d80f4ff5-ef9d-5265-b7d6-4c1c56df98f3
-- title:
--   Syracuse 15-step descent, wave 29 chunk 195 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 195 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_8f.Def_syracuseSevenMod32New30Step14Wave29Chunk195Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk195 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk195Classes) :
    syracuseStep^[15] n < n := by sorry
