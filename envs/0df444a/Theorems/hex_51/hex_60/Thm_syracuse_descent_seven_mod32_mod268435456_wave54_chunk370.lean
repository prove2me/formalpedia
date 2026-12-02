-- Prove2me | Theorems.hex_51.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk370
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk370
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.655563+00:00
-- url     : https://prove2.me/theorems/5160b9b4-8151-5c83-bfd8-b9190dbea262
-- title:
--   Syracuse 15-step descent, wave 54 chunk 370 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 370 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_44.Def_syracuseSevenMod32New32Step18Wave54Chunk370Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk370 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk370Classes) :
    syracuseStep^[19] n < n := by sorry
