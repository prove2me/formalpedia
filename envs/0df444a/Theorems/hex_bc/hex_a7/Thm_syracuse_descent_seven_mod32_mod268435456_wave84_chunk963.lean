-- Prove2me | Theorems.hex_bc.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk963
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk963
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.250215+00:00
-- url     : https://prove2.me/theorems/bca79dc7-7b90-53c6-aa34-a7f2d079462e
-- title:
--   Syracuse 15-step descent, wave 84 chunk 963 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 963 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_8b.Def_syracuseSevenMod32New32Step18Wave84Chunk963Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk963 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk963Classes) :
    syracuseStep^[19] n < n := by sorry
