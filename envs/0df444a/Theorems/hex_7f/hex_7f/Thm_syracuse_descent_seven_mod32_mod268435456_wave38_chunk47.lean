-- Prove2me | Theorems.hex_7f.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk47
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk47
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:24.078145+00:00
-- url     : https://prove2.me/theorems/7f7f0646-53f9-53a1-8cf2-1174cd8006b5
-- title:
--   Syracuse 15-step descent, wave 38 chunk 47 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 47 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_f3.Def_syracuseSevenMod32New32Step18Wave38Chunk47Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk47 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk47Classes) :
    syracuseStep^[19] n < n := by sorry
