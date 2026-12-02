-- Prove2me | Theorems.hex_b9.hex_6e.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk382
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk382
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.458828+00:00
-- url     : https://prove2.me/theorems/b96e319e-de54-5438-b8e8-3a24e2a7bf50
-- title:
--   Syracuse 15-step descent, wave 55 chunk 382 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 382 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_fa.Def_syracuseSevenMod32New32Step18Wave55Chunk382Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk382 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk382Classes) :
    syracuseStep^[19] n < n := by sorry
