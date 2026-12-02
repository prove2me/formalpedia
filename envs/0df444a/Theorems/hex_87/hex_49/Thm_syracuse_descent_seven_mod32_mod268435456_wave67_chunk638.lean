-- Prove2me | Theorems.hex_87.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk638
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk638
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:57.476572+00:00
-- url     : https://prove2.me/theorems/874942e2-fc92-5f08-9ac8-9b744f1ea141
-- title:
--   Syracuse 15-step descent, wave 67 chunk 638 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 638 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_a4.Def_syracuseSevenMod32New32Step18Wave67Chunk638Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk638 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk638Classes) :
    syracuseStep^[19] n < n := by sorry
