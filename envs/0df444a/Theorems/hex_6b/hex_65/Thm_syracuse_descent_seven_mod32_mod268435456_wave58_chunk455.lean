-- Prove2me | Theorems.hex_6b.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk455
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk455
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.81825+00:00
-- url     : https://prove2.me/theorems/6b657e14-bb24-52a5-b9a2-eed759dce769
-- title:
--   Syracuse 15-step descent, wave 58 chunk 455 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 455 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_1b.Def_syracuseSevenMod32New32Step18Wave58Chunk455Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk455 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk455Classes) :
    syracuseStep^[19] n < n := by sorry
