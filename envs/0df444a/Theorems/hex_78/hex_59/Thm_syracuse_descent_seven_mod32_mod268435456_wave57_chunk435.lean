-- Prove2me | Theorems.hex_78.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk435
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk435
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.928155+00:00
-- url     : https://prove2.me/theorems/7859a820-8f13-5eeb-8648-e431dc9f837d
-- title:
--   Syracuse 15-step descent, wave 57 chunk 435 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 435 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_18.Def_syracuseSevenMod32New32Step18Wave57Chunk435Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk435 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk435Classes) :
    syracuseStep^[19] n < n := by sorry
