-- Prove2me | Theorems.hex_da.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk64
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk64
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.161283+00:00
-- url     : https://prove2.me/theorems/da09eb43-0d09-5ffb-890e-73cf85fecd6a
-- title:
--   Syracuse 15-step descent, wave 39 chunk 64 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 64 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_0a.Def_syracuseSevenMod32New32Step18Wave39Chunk64Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk64 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk64Classes) :
    syracuseStep^[19] n < n := by sorry
