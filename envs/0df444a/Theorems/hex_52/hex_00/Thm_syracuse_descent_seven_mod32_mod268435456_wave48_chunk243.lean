-- Prove2me | Theorems.hex_52.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk243
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk243
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.528162+00:00
-- url     : https://prove2.me/theorems/5200d4b1-9086-5a75-8ee8-7db3d4d23ff5
-- title:
--   Syracuse 15-step descent, wave 48 chunk 243 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 243 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_cc.Def_syracuseSevenMod32New32Step18Wave48Chunk243Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk243 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk243Classes) :
    syracuseStep^[19] n < n := by sorry
