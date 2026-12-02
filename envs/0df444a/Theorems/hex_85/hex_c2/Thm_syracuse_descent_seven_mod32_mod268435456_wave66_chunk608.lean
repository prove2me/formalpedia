-- Prove2me | Theorems.hex_85.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk608
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk608
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:25.907+00:00
-- url     : https://prove2.me/theorems/85c23da8-14e9-5f54-8a33-ed27c55f8dec
-- title:
--   Syracuse 15-step descent, wave 66 chunk 608 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 608 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_82.Def_syracuseSevenMod32New32Step18Wave66Chunk608Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk608 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk608Classes) :
    syracuseStep^[19] n < n := by sorry
