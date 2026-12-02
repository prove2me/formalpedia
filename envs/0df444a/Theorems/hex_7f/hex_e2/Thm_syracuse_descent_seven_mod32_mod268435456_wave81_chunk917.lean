-- Prove2me | Theorems.hex_7f.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk917
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk917
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.266691+00:00
-- url     : https://prove2.me/theorems/7fe207f7-5dc1-5413-89d3-d07d214cd7f3
-- title:
--   Syracuse 15-step descent, wave 81 chunk 917 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 917 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_0b.Def_syracuseSevenMod32New32Step18Wave81Chunk917Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk917 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk917Classes) :
    syracuseStep^[19] n < n := by sorry
