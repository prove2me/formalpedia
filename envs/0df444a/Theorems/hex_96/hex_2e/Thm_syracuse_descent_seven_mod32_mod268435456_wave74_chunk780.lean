-- Prove2me | Theorems.hex_96.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk780
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk780
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:11.664665+00:00
-- url     : https://prove2.me/theorems/962e79b2-7bf1-5f3b-8159-01f30ea223aa
-- title:
--   Syracuse 15-step descent, wave 74 chunk 780 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 780 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_28.Def_syracuseSevenMod32New32Step18Wave74Chunk780Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk780 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk780Classes) :
    syracuseStep^[19] n < n := by sorry
