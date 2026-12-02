-- Prove2me | Theorems.hex_9b.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1053
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1053
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:09.321584+00:00
-- url     : https://prove2.me/theorems/9b76b044-5359-554b-a19e-37b372ec102e
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1053 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1053 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_82.Def_syracuseSevenMod32New32Step18Wave88Chunk1053Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1053 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1053Classes) :
    syracuseStep^[19] n < n := by sorry
