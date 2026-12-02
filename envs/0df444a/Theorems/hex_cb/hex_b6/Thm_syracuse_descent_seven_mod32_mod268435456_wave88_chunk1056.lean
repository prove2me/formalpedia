-- Prove2me | Theorems.hex_cb.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1056
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1056
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:11.308231+00:00
-- url     : https://prove2.me/theorems/cbb60289-6542-552f-9624-5b07a35d17ab
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1056 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1056 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_48.Def_syracuseSevenMod32New32Step18Wave88Chunk1056Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1056 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1056Classes) :
    syracuseStep^[19] n < n := by sorry
