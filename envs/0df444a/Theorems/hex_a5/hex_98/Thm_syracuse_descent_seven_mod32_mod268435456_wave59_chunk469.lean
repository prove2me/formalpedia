-- Prove2me | Theorems.hex_a5.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk469
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk469
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.343399+00:00
-- url     : https://prove2.me/theorems/a598eecc-aa24-5e0b-ac05-dabf91653f78
-- title:
--   Syracuse 15-step descent, wave 59 chunk 469 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 469 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_9e.Def_syracuseSevenMod32New32Step18Wave59Chunk469Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk469 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk469Classes) :
    syracuseStep^[19] n < n := by sorry
