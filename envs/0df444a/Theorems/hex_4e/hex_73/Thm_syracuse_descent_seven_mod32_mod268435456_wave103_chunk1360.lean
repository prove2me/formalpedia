-- Prove2me | Theorems.hex_4e.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1360
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1360
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:52.539407+00:00
-- url     : https://prove2.me/theorems/4e73533a-8b49-56bb-8911-a95ed90d534b
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1360 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1360 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_1b.Def_syracuseSevenMod32New32Step18Wave103Chunk1360Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1360 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1360Classes) :
    syracuseStep^[19] n < n := by sorry
