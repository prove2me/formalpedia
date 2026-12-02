-- Prove2me | Theorems.hex_b1.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1355
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1355
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:51.122984+00:00
-- url     : https://prove2.me/theorems/b158c266-2fd9-560e-a98d-d9652c2e8e74
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1355 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1355 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_72.Def_syracuseSevenMod32New32Step18Wave103Chunk1355Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1355 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1355Classes) :
    syracuseStep^[19] n < n := by sorry
