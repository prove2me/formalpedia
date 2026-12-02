-- Prove2me | Theorems.hex_c0.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk574
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk574
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:44.691293+00:00
-- url     : https://prove2.me/theorems/c0b09363-400b-5504-9090-47eb076df196
-- title:
--   Syracuse 15-step descent, wave 64 chunk 574 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 574 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_55.Def_syracuseSevenMod32New32Step18Wave64Chunk574Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk574 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk574Classes) :
    syracuseStep^[19] n < n := by sorry
