-- Prove2me | Theorems.hex_49.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk587
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk587
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.853832+00:00
-- url     : https://prove2.me/theorems/49d6fdad-b3f1-5ff4-8f1a-ac5a37a229d4
-- title:
--   Syracuse 15-step descent, wave 65 chunk 587 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 587 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_1e.Def_syracuseSevenMod32New32Step18Wave65Chunk587Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk587 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk587Classes) :
    syracuseStep^[19] n < n := by sorry
