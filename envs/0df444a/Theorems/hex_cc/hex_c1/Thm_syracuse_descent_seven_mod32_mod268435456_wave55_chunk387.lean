-- Prove2me | Theorems.hex_cc.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk387
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk387
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:14.95463+00:00
-- url     : https://prove2.me/theorems/ccc164ca-4ad4-5ef8-8429-86019d11ee58
-- title:
--   Syracuse 15-step descent, wave 55 chunk 387 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 387 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_0a.Def_syracuseSevenMod32New32Step18Wave55Chunk387Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk387 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk387Classes) :
    syracuseStep^[19] n < n := by sorry
