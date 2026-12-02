-- Prove2me | Theorems.hex_5f.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk914
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk914
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.352452+00:00
-- url     : https://prove2.me/theorems/5f1c4b09-5df4-5a16-bd91-8d03270588e9
-- title:
--   Syracuse 15-step descent, wave 81 chunk 914 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 914 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_46.Def_syracuseSevenMod32New32Step18Wave81Chunk914Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk914 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk914Classes) :
    syracuseStep^[19] n < n := by sorry
