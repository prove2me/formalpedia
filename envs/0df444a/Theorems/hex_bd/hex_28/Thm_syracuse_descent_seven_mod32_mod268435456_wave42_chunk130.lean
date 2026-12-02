-- Prove2me | Theorems.hex_bd.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk130
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk130
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.659659+00:00
-- url     : https://prove2.me/theorems/bd28cda2-4843-5c40-927d-12143f3e5bcb
-- title:
--   Syracuse 15-step descent, wave 42 chunk 130 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 130 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_fa.Def_syracuseSevenMod32New32Step18Wave42Chunk130Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk130 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk130Classes) :
    syracuseStep^[19] n < n := by sorry
