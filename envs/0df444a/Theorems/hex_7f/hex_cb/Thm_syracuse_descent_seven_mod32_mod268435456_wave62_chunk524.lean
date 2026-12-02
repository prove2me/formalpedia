-- Prove2me | Theorems.hex_7f.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk524
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk524
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.365494+00:00
-- url     : https://prove2.me/theorems/7fcb2d0b-4f5b-5cd0-a756-5ac9b34ced36
-- title:
--   Syracuse 15-step descent, wave 62 chunk 524 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 524 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_ca.Def_syracuseSevenMod32New32Step18Wave62Chunk524Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk524 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk524Classes) :
    syracuseStep^[19] n < n := by sorry
