-- Prove2me | Theorems.hex_ac.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk520
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk520
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:03.386161+00:00
-- url     : https://prove2.me/theorems/ac9e5b1a-cfca-565f-95c3-e164c9f25f5e
-- title:
--   Syracuse 15-step descent, wave 61 chunk 520 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 520 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_1b.Def_syracuseSevenMod32New32Step18Wave61Chunk520Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk520 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk520Classes) :
    syracuseStep^[19] n < n := by sorry
