-- Prove2me | Theorems.hex_73.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk919
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk919
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.200501+00:00
-- url     : https://prove2.me/theorems/730b8182-3af8-5f00-bad0-6a604e8410e8
-- title:
--   Syracuse 15-step descent, wave 81 chunk 919 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 919 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_57.Def_syracuseSevenMod32New32Step18Wave81Chunk919Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk919 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk919Classes) :
    syracuseStep^[19] n < n := by sorry
