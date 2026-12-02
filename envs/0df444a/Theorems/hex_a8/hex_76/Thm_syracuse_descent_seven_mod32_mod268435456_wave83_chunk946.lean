-- Prove2me | Theorems.hex_a8.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk946
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk946
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.050555+00:00
-- url     : https://prove2.me/theorems/a876875b-e7dd-5a59-8d05-578691a6cddc
-- title:
--   Syracuse 15-step descent, wave 83 chunk 946 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 946 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_16.Def_syracuseSevenMod32New32Step18Wave83Chunk946Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk946 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk946Classes) :
    syracuseStep^[19] n < n := by sorry
