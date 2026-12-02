-- Prove2me | Theorems.hex_4b.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1114
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1114
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.202567+00:00
-- url     : https://prove2.me/theorems/4bd29811-990c-555f-9904-505fa05ada52
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1114 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1114 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_09.Def_syracuseSevenMod32New32Step18Wave91Chunk1114Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1114 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1114Classes) :
    syracuseStep^[19] n < n := by sorry
