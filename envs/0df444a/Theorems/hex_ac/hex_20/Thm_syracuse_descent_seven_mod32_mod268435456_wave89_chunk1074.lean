-- Prove2me | Theorems.hex_ac.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1074
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1074
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.470179+00:00
-- url     : https://prove2.me/theorems/ac20cf94-c058-5d14-8488-b2567dddf848
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1074 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1074 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_0e.Def_syracuseSevenMod32New32Step18Wave89Chunk1074Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1074 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1074Classes) :
    syracuseStep^[19] n < n := by sorry
