-- Prove2me | Theorems.hex_69.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk496
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk496
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.602682+00:00
-- url     : https://prove2.me/theorems/690fb937-254b-50eb-bbce-146dc9acfd71
-- title:
--   Syracuse 15-step descent, wave 60 chunk 496 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 496 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_6c.Def_syracuseSevenMod32New32Step18Wave60Chunk496Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk496 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk496Classes) :
    syracuseStep^[19] n < n := by sorry
