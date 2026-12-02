-- Prove2me | Theorems.hex_a3.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk916
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk916
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.389917+00:00
-- url     : https://prove2.me/theorems/a3d6ac7a-1bb6-53f7-a6b6-efa0d09ad2db
-- title:
--   Syracuse 15-step descent, wave 81 chunk 916 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 916 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_71.Def_syracuseSevenMod32New32Step18Wave81Chunk916Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk916 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk916Classes) :
    syracuseStep^[19] n < n := by sorry
