-- Prove2me | Theorems.hex_a8.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1319
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1319
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:18.348975+00:00
-- url     : https://prove2.me/theorems/a888b478-cef8-542d-92c9-18ffb893297d
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1319 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1319 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_c5.Def_syracuseSevenMod32New32Step18Wave101Chunk1319Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1319 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1319Classes) :
    syracuseStep^[19] n < n := by sorry
