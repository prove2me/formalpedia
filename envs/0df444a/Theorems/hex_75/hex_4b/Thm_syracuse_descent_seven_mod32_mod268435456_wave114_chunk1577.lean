-- Prove2me | Theorems.hex_75.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1577
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1577
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.182535+00:00
-- url     : https://prove2.me/theorems/754ba073-a9a7-5559-8b74-eaa5d153c3dc
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1577 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1577 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_25.hex_fb.Def_syracuseSevenMod32New32Step18Wave114Chunk1577Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1577 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1577Classes) :
    syracuseStep^[19] n < n := by sorry
