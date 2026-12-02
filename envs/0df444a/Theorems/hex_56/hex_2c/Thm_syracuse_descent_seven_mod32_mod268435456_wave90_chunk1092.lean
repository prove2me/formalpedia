-- Prove2me | Theorems.hex_56.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1092
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1092
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.387162+00:00
-- url     : https://prove2.me/theorems/562c5b30-fca5-53a9-9954-602422e9334a
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1092 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1092 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_b5.Def_syracuseSevenMod32New32Step18Wave90Chunk1092Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1092 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1092Classes) :
    syracuseStep^[19] n < n := by sorry
