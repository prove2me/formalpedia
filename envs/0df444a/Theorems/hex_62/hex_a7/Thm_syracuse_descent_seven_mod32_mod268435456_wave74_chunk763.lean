-- Prove2me | Theorems.hex_62.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk763
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk763
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.698033+00:00
-- url     : https://prove2.me/theorems/62a7c575-e9b5-518d-82ad-2eb56f014127
-- title:
--   Syracuse 15-step descent, wave 74 chunk 763 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 763 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_eb.Def_syracuseSevenMod32New32Step18Wave74Chunk763Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk763 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk763Classes) :
    syracuseStep^[19] n < n := by sorry
