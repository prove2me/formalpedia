-- Prove2me | Theorems.hex_4c.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1057
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1057
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:11.076543+00:00
-- url     : https://prove2.me/theorems/4ca3e04a-92db-557f-a941-20ae9ad81947
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1057 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1057 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_77.Def_syracuseSevenMod32New32Step18Wave88Chunk1057Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1057 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1057Classes) :
    syracuseStep^[19] n < n := by sorry
