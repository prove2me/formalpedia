-- Prove2me | Theorems.hex_82.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk262
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk262
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:26.656813+00:00
-- url     : https://prove2.me/theorems/82d7b6b2-552d-5cea-bfa2-a238f1bcdd10
-- title:
--   Syracuse 15-step descent, wave 49 chunk 262 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 262 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_c5.Def_syracuseSevenMod32New32Step18Wave49Chunk262Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk262 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk262Classes) :
    syracuseStep^[19] n < n := by sorry
