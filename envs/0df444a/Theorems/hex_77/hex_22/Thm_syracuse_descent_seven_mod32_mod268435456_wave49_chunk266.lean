-- Prove2me | Theorems.hex_77.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk266
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk266
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.128401+00:00
-- url     : https://prove2.me/theorems/77225734-2dcf-542e-aefb-b728af804ccb
-- title:
--   Syracuse 15-step descent, wave 49 chunk 266 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 266 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_c9.Def_syracuseSevenMod32New32Step18Wave49Chunk266Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk266 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk266Classes) :
    syracuseStep^[19] n < n := by sorry
