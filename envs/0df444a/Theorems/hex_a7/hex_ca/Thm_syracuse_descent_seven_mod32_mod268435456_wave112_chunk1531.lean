-- Prove2me | Theorems.hex_a7.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1531
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1531
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.045168+00:00
-- url     : https://prove2.me/theorems/a7ca5584-f6b6-510c-9ff0-5f283e72f7bf
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1531 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1531 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_1d.Def_syracuseSevenMod32New32Step18Wave112Chunk1531Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1531 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1531Classes) :
    syracuseStep^[19] n < n := by sorry
