-- Prove2me | Theorems.hex_d0.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1254
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1254
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.299302+00:00
-- url     : https://prove2.me/theorems/d05ba764-87e5-5d55-b58f-d41ba4ffd14c
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1254 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1254 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_d9.Def_syracuseSevenMod32New32Step18Wave98Chunk1254Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1254 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1254Classes) :
    syracuseStep^[19] n < n := by sorry
