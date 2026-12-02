-- Prove2me | Theorems.hex_8d.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk349
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk349
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.946224+00:00
-- url     : https://prove2.me/theorems/8d2aba9a-86cb-5419-934d-f0e9b1dfd81c
-- title:
--   Syracuse 15-step descent, wave 53 chunk 349 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 349 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_69.Def_syracuseSevenMod32New32Step18Wave53Chunk349Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk349 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk349Classes) :
    syracuseStep^[19] n < n := by sorry
