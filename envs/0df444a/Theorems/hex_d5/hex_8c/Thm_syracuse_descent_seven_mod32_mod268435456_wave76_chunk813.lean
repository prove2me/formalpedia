-- Prove2me | Theorems.hex_d5.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk813
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk813
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.5399+00:00
-- url     : https://prove2.me/theorems/d58c7ad9-4787-5925-bdb9-f976735b75b6
-- title:
--   Syracuse 15-step descent, wave 76 chunk 813 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 813 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_75.Def_syracuseSevenMod32New32Step18Wave76Chunk813Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk813 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk813Classes) :
    syracuseStep^[19] n < n := by sorry
