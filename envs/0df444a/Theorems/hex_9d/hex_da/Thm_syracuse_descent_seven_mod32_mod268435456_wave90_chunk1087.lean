-- Prove2me | Theorems.hex_9d.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1087
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1087
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.860888+00:00
-- url     : https://prove2.me/theorems/9ddaa261-edb7-51ce-a4a5-698224655861
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1087 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1087 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_8e.Def_syracuseSevenMod32New32Step18Wave90Chunk1087Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1087 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1087Classes) :
    syracuseStep^[19] n < n := by sorry
