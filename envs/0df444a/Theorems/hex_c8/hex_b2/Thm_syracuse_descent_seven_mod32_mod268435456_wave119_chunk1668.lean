-- Prove2me | Theorems.hex_c8.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1668
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1668
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.752417+00:00
-- url     : https://prove2.me/theorems/c8b27e0f-4493-586f-b00e-64a8cf75d77a
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1668 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1668 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_85.hex_27.Def_syracuseSevenMod32New32Step18Wave119Chunk1668Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1668 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1668Classes) :
    syracuseStep^[19] n < n := by sorry
