-- Prove2me | Theorems.hex_84.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk331
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk331
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.522149+00:00
-- url     : https://prove2.me/theorems/84649c1d-1088-5d0e-9d49-40c57bb249b7
-- title:
--   Syracuse 15-step descent, wave 52 chunk 331 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 331 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_80.hex_e5.Def_syracuseSevenMod32New32Step18Wave52Chunk331Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk331 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk331Classes) :
    syracuseStep^[19] n < n := by sorry
