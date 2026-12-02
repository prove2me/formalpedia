-- Prove2me | Theorems.hex_54.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1223
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1223
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:25.841423+00:00
-- url     : https://prove2.me/theorems/54f89702-d511-5470-9b3e-e245a065befb
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1223 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1223 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_7e.Def_syracuseSevenMod32New32Step18Wave97Chunk1223Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1223 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1223Classes) :
    syracuseStep^[19] n < n := by sorry
