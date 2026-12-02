-- Prove2me | Theorems.hex_9e.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk133
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk133
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.179415+00:00
-- url     : https://prove2.me/theorems/9ec627bd-809f-5752-837f-5c622a1a7803
-- title:
--   Syracuse 15-step descent, wave 42 chunk 133 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 133 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_2b.Def_syracuseSevenMod32New32Step18Wave42Chunk133Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk133 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk133Classes) :
    syracuseStep^[19] n < n := by sorry
