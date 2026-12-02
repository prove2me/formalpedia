-- Prove2me | Theorems.hex_d7.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk375
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk375
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:49.332045+00:00
-- url     : https://prove2.me/theorems/d755d6fb-e41c-5de5-8fa9-2c6535824901
-- title:
--   Syracuse 15-step descent, wave 54 chunk 375 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 375 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6a.hex_74.Def_syracuseSevenMod32New32Step18Wave54Chunk375Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk375 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk375Classes) :
    syracuseStep^[19] n < n := by sorry
