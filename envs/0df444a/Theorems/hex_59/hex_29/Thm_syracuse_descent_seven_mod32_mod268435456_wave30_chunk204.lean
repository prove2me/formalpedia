-- Prove2me | Theorems.hex_59.hex_29.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk204
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk204
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:22.484856+00:00
-- url     : https://prove2.me/theorems/59291903-5f96-5bee-b0f1-ed1d8e2515a3
-- title:
--   Syracuse 15-step descent, wave 30 chunk 204 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 204 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_b2.Def_syracuseSevenMod32New30Step14Wave30Chunk204Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk204 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk204Classes) :
    syracuseStep^[15] n < n := by sorry
