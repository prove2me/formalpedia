-- Prove2me | Theorems.hex_b7.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk933
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk933
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.806158+00:00
-- url     : https://prove2.me/theorems/b714a83f-d42a-54a0-8af3-085c4f78877b
-- title:
--   Syracuse 15-step descent, wave 82 chunk 933 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 933 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_37.Def_syracuseSevenMod32New32Step18Wave82Chunk933Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk933 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk933Classes) :
    syracuseStep^[19] n < n := by sorry
