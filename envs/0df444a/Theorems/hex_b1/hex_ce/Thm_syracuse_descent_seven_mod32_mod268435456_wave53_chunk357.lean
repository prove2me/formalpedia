-- Prove2me | Theorems.hex_b1.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk357
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk357
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.89894+00:00
-- url     : https://prove2.me/theorems/b1cee14e-ca9a-54f4-9df2-3bc3999c4369
-- title:
--   Syracuse 15-step descent, wave 53 chunk 357 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 357 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_f8.Def_syracuseSevenMod32New32Step18Wave53Chunk357Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk357 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk357Classes) :
    syracuseStep^[19] n < n := by sorry
