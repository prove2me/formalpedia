-- Prove2me | Theorems.hex_61.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk726
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk726
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:05.845085+00:00
-- url     : https://prove2.me/theorems/615bd93a-63e7-5dd5-9bc2-525a9c53d37e
-- title:
--   Syracuse 15-step descent, wave 72 chunk 726 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 726 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_4d.Def_syracuseSevenMod32New32Step18Wave72Chunk726Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk726 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk726Classes) :
    syracuseStep^[19] n < n := by sorry
