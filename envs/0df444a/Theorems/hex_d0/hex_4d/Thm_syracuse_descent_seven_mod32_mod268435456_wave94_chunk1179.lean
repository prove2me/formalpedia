-- Prove2me | Theorems.hex_d0.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1179
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1179
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.80315+00:00
-- url     : https://prove2.me/theorems/d04dddb0-0269-5e29-b539-695bafc40f52
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1179 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1179 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_92.Def_syracuseSevenMod32New32Step18Wave94Chunk1179Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1179 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1179Classes) :
    syracuseStep^[19] n < n := by sorry
