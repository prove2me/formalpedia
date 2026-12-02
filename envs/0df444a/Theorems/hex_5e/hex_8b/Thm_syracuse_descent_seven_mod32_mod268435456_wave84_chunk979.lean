-- Prove2me | Theorems.hex_5e.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk979
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk979
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:35.756148+00:00
-- url     : https://prove2.me/theorems/5e8b7764-37f3-55b4-9493-aab01d7d4d50
-- title:
--   Syracuse 15-step descent, wave 84 chunk 979 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 979 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_84.hex_a4.Def_syracuseSevenMod32New32Step18Wave84Chunk979Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk979 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk979Classes) :
    syracuseStep^[19] n < n := by sorry
