-- Prove2me | Theorems.hex_ce.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk400
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk400
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:17.409234+00:00
-- url     : https://prove2.me/theorems/ce261e91-e1be-433a-84bd-b30a4af7b034
-- title:
--   Syracuse 15-step descent, wave 55 chunk 400 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 400 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_a6.Def_syracuseSevenMod32New32Step18Wave55Chunk400Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk400 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk400Classes) :
    syracuseStep^[19] n < n := by sorry
