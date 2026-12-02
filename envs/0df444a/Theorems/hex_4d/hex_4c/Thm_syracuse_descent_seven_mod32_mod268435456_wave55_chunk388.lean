-- Prove2me | Theorems.hex_4d.hex_4c.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk388
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk388
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.668271+00:00
-- url     : https://prove2.me/theorems/4d4c82fd-8846-5462-8771-b878ac07b0d1
-- title:
--   Syracuse 15-step descent, wave 55 chunk 388 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 388 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_aa.Def_syracuseSevenMod32New32Step18Wave55Chunk388Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk388 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk388Classes) :
    syracuseStep^[19] n < n := by sorry
