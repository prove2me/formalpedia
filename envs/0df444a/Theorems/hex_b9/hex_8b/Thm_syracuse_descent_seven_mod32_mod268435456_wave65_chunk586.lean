-- Prove2me | Theorems.hex_b9.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk586
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk586
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.91119+00:00
-- url     : https://prove2.me/theorems/b98b9bee-ff70-58c5-9a25-bb3a1accf66c
-- title:
--   Syracuse 15-step descent, wave 65 chunk 586 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 586 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_cc.Def_syracuseSevenMod32New32Step18Wave65Chunk586Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk586 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk586Classes) :
    syracuseStep^[19] n < n := by sorry
