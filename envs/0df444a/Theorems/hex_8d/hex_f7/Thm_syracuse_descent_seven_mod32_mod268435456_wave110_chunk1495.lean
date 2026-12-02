-- Prove2me | Theorems.hex_8d.hex_f7.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1495
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1495
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.309157+00:00
-- url     : https://prove2.me/theorems/8df7c43a-5d87-5cfd-aecd-81fd2241f1c3
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1495 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1495 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_34.Def_syracuseSevenMod32New32Step18Wave110Chunk1495Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1495 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1495Classes) :
    syracuseStep^[19] n < n := by sorry
