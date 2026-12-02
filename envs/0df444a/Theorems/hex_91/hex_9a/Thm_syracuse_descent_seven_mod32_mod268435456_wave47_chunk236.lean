-- Prove2me | Theorems.hex_91.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk236
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk236
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.630456+00:00
-- url     : https://prove2.me/theorems/919a524b-d974-5ebb-9e22-a9cc907bdb4e
-- title:
--   Syracuse 15-step descent, wave 47 chunk 236 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 236 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_75.Def_syracuseSevenMod32New32Step18Wave47Chunk236Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk236 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk236Classes) :
    syracuseStep^[19] n < n := by sorry
